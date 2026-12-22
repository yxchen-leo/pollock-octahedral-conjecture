import FiveTransfer
import Mathlib.Data.Finset.Card

set_option autoImplicit false

/-!
Table 1. Each row lists the missing exponents. A bitwise equality certifies
both inclusions, and strict ordering certifies that no index was counted twice.
-/
namespace Octahedral.Omissions

def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| encode xs

theorem bit_encode (xs : List ℕ) (n : ℕ) : (encode xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [encode,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,
      List.mem_cons]
    exact or_congr (by omega) Iff.rfl

def ordered : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, x :: xs => decide (lo ≤ x) && ordered (x+1) xs

theorem distinct {xs : List ℕ} {lo : ℕ} (h : ordered lo xs) :
    xs.Nodup ∧ ∀ x ∈ xs, lo ≤ x := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨nd,hb⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun e => (Nat.lt_irrefl x) (hb x e),nd⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    · exact h.1.trans ((Nat.le_succ _).trans (hb a ha))

def missing (f : ℕ → ℕ) (k n : ℕ) : Prop :=
  n < 16384 ∧ ¬ ∃ t : Fin k → ℕ, n = ∑ i, f (t i)

def bits (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  let mask := 2^16384-1
  mask ^^^ (iter f 30 k &&& mask)

theorem missing_iff {f : ℕ → ℕ} {k : ℕ} {xs : List ℕ}
    (hf : ∀ n, 30 ≤ n → 16384 ≤ f n)
    (hb : encode xs = bits f k) (n : ℕ) : n ∈ xs ↔ missing f k n := by
  rw [← bit_encode, hb, bits, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hn : n < 16384
  · have e : (iter f 30 k).testBit n = true ↔ ∃ t : Fin k → ℕ, n = ∑ i, f (t i) := by
      rw [mask_spec]
      constructor
      · rintro ⟨t,_,ht⟩; exact ⟨t,ht⟩
      · rintro ⟨t,ht⟩
        refine ⟨t,fun i => ?_,ht⟩
        have hu : f (t i) ≤ n := by
          rw [ht]
          exact Finset.single_le_sum (f := fun j => f (t j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact lt_of_not_ge fun h => hn.not_ge ((hf _ h).trans hu)
    unfold missing
    rw [← e]
    cases ht : (iter f 30 k).testBit n <;> simp [hn]
  · simp [hn, missing]

def Stats (f : ℕ → ℕ) (k count largest : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ n, n ∈ s ↔ missing f k n) ∧ s.card = count ∧
    (∀ n ∈ s, n ≤ largest) ∧ (count ≠ 0 → largest ∈ s)

theorem stats_of_check {f : ℕ → ℕ} {k c l : ℕ} (xs : List ℕ)
    (hf : ∀ n, 30 ≤ n → 16384 ≤ f n)
    (ok : ordered 0 xs = true ∧ xs.length = c ∧ encode xs = bits f k ∧
      xs.all (fun n => decide (n ≤ l)) = true ∧ (c ≠ 0 → l ∈ xs)) :
    Stats f k c l := by
  obtain ⟨ho,hc,hb,hl,he⟩ := ok
  refine ⟨xs.toFinset,?_,(List.toFinset_card_of_nodup (distinct ho).1).trans hc,?_,?_⟩
  · intro n
    rw [List.mem_toFinset,missing_iff hf hb]
  · exact fun n hn => of_decide_eq_true (List.all_eq_true.mp hl n (List.mem_toFinset.mp hn))
  · exact fun h => List.mem_toFinset.mpr (he h)

theorem beyond_octahedral (n : ℕ) (hn : 30 ≤ n) : 16384 ≤ octahedral n :=
  le_trans (by decide : 16384 ≤ octahedral 30) (mono_oct hn)

theorem beyond_shifted (n : ℕ) (hn : 30 ≤ n) : 16384 ≤ shifted n := by
  unfold shifted
  have h := mono_oct (x:=31) (y:=n+1) (by omega)
  have : 16385 ≤ octahedral 31 := by decide
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def shifted5 : List ℕ :=
  [1,2,3,4,6,7,8,9,11,12,13,14,16,17,19,21,
   22,24,26,27,29,30,31,32,34,35,37,39,40,42,44,45,
   47,49,50,52,55,56,57,60,62,65,67,68,69,70,73,74,
   75,78,80,81,82,83,85,87,88,92,93,95,98,100,103,105,
   106,108,110,111,113,116,118,119,121,123,124,126,128,131,133,135,
   136,141,144,146,148,149,151,153,154,157,158,159,161,162,164,166,
   167,169,171,174,176,179,182,184,185,187,189,192,194,195,197,200,
   201,202,205,207,208,210,212,214,219,220,223,225,226,227,228,232,
   233,237,238,243,246,251,255,260,261,264,268,269,280,281,285,286,
   287,293,294,298,299,303,304,306,307,310,311,312,322,325,328,330,
   335,340,345,346,347,360,365,370,372,373,378,382,383,387,388,395,
   406,407,412,413,424,425,426,430,431,433,438,444,448,449,451,456,
   457,462,467,473,474,485,486,489,491,492,494,497,499,505,509,510,
   512,517,522,523,527,528,532,533,535,540,550,552,553,555,557,558,
   565,569,570,571,575,576,593,594,599,602,607,611,612,618,619,624,
   629,631,632,636,637,640,642,644,645,649,650,654,655,668,672,673,
   678,682,685,698,703,706,711,716,720,721,731,744,756,757,764,767,
   769,782,785,786,787,795,799,800,805,811,823,827,828,830,833,843,
   848,852,861,865,866,869,870,871,876,877,883,894,896,901,902,907,
   912,932,937,945,950,954,955,957,967,968,972,973,975,998,1011,1014,
   1016,1021,1023,1036,1041,1046,1056,1057,1059,1064,1074,1082,1095,1099,1100,1102,
   1107,1112,1123,1140,1154,1158,1159,1166,1176,1195,1202,1219,1220,1225,1237,1245,
   1250,1253,1255,1268,1272,1298,1304,1311,1314,1316,1321,1332,1339,1347,1352,1357,
   1370,1382,1418,1437,1449,1459,1460,1461,1466,1475,1484,1497,1502,1542,1545,1563,
   1583,1621,1639,1642,1647,1682,1683,1685,1687,1689,1690,1700,1719,1723,1743,1749,
   1755,1761,1766,1774,1791,1809,1822,1835,1840,1857,1870,1901,1906,1936,1941,1947,
   1949,1972,1982,1985,1998,2002,2013,2038,2066,2092,2100,2118,2120,2122,2135,2145,
   2153,2161,2193,2205,2206,2211,2232,2261,2306,2365,2380,2464,2482,2486,2644,2705,
   2782,2822,2917,2922,2924,2927,3010,3047,3060,3125,3137,3145,3148,3186,3191,3203,
   3224,3265,3270,3282,3360,3372,3438,3449,3502,3517,3547,3583,3607,3608,3619,3624,
   3685,3710,3751,3756,3792,3815,3817,3846,3866,3894,3950,4067,4089,4248,4374,4407,
   4415,4699,4740,4992,5133,5138,5642,5975,6010,6285,6448,6610,6660,6792,7270,7457,
   8880,10210,11325,11574,11782,13142,14168]

theorem shifted_stats_5 : Stats shifted 5 519 14168 :=
  stats_of_check shifted5 beyond_shifted (by decide +kernel)

private def shifted6 : List ℕ :=
  [1,2,3,4,6,7,8,9,11,12,13,14,16,17,19,21,
   22,24,26,27,29,31,32,34,35,37,39,40,42,44,45,47,
   49,50,52,55,57,60,62,65,67,70,73,74,75,78,80,83,
   85,87,88,92,93,98,100,103,105,110,111,113,116,118,121,123,
   124,126,128,131,136,141,146,149,151,153,154,159,162,164,166,167,
   169,171,176,179,184,187,189,192,194,197,200,202,205,207,210,212,
   219,225,228,232,237,238,243,251,269,286,298,303,304,311,312,330,
   365,378,383,388,430,431,449,456,467,491,510,517,528,540,570,575,
   576,612,636,637,642,654,655,716,721,787,800,848,866,912,950,1016,
   1041,1100,1502]

theorem shifted_stats_6 : Stats shifted 6 147 1502 :=
  stats_of_check shifted6 beyond_shifted (by decide +kernel)

private def shifted7 : List ℕ :=
  [1,2,3,4,6,7,8,9,11,12,13,14,16,17,19,21,
   22,24,26,27,29,31,32,34,37,39,40,42,44,45,47,49,
   50,52,55,57,60,62,65,67,70,75,78,80,83,85,88,92,
   93,98,103,105,110,116,118,121,123,128,131,136,141,146,154,159,
   164,167,169,171,184,189,194,197,202,205,207,210,212,237,243]

theorem shifted_stats_7 : Stats shifted 7 79 243 :=
  stats_of_check shifted7 beyond_shifted (by decide +kernel)

private def octahedral5 : List ℕ :=
  [11,16,17,29,34,35,36,42,49,54,55,60,61,67,72,73,
   74,78,79,80,115,118,121,128,140,156,162,163,169,181,187,194,
   199,200,205,206,207,212,213,219,224,225,230,242,248,260,265,266,
   273,285,286,290,291,303,308,309,315,327,333,387,392,393,411,412,
   417,418,443,453,456,461,472,478,494,499,504,522,532,537,538,555,
   557,560,562,563,570,598,604,607,616,617,623,629,634,645,649,650,
   687,711,725,736,749,769,772,790,791,804,810,832,838,848,857,870,
   874,875,876,881,882,888,906,950,959,972,1019,1046,1079,1104,1112,1145,
   1224,1230,1258,1277,1316,1319,1337,1344,1357,1362,1375,1423,1442,1464,1480,1626,
   1644,1687,1688,1694,1705,1748,1754,1760,1766,1771,1779,1796,1862,1946,2125,2166,
   2210,2922,2929,3065,3150,3208,3229,3365,3507,3612,3624,3851,4072,4253,4379,4704,
   6015,6453,7275,11579]

theorem octahedral_stats_5 : Stats octahedral 5 180 11579 :=
  stats_of_check octahedral5 beyond_octahedral (by decide +kernel)

private def octahedral6 : List ℕ :=
  [17,35,55,61,73,79,80,200,206,213,225,309]

theorem octahedral_stats_6 : Stats octahedral 6 12 309 :=
  stats_of_check octahedral6 beyond_octahedral (by decide +kernel)

private def octahedral7 : List ℕ :=
  []

theorem octahedral_stats_7 : Stats octahedral 7 0 0 :=
  stats_of_check octahedral7 beyond_octahedral (by decide +kernel)

end Octahedral.Omissions
