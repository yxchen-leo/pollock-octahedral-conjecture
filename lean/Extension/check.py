"""Check the Pollock proofs. Supply --full to include all grid data and the final results."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1] / 'scripts'))
import check_lean as base

# Juan Pablo Traverso Gianini, Apache-2.0. Sources at commit
# 783ec66b0db2ff2acf75cc2cd22a9e69737411b5, normalized to LF.
VENDOR = {
    'Minkowski.lean': 'a0bf76db6b607d60a7c299075f6cf1836118f9e8801e373fdb165a4c17983524',
    'Unimodular.lean': '5e50b8670833cb2ac3821aaf6c9ea0fd6a7aeb37bf9564f79be72d50d4722672',
    'Construct.lean': '7060bd6f97da031543700779948b1128267b30fe510fc44a546254c6c2f75716',
    'Arith.lean': '44fa1f84045e4fbbfd6f5a57bf9346a3f2f6e0362b882e95511b0d9562e8fcd9',
    'Main.lean': '5da52239e43b22b3b3bf66294f5314b7dd5f0b4be5f05d63bf497e0f6d7b09b1',
    'LICENSE': 'c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4',
}
EXTRA = [f'ThreeSquaresLib/{Path(x).stem}' for x in VENDOR if x.endswith('.lean')] + [
    'LatticeTransfer', 'ThreeRegular', 'RegularTable', 'CoverLocal', 'CubicFilter',
    'CoverBands', 'LocalProfiles', 'LocalMasks', 'LocalEntry', 'GridCRT', 'GridPoint',
    'DirectParams', 'GridData', 'GridEngine', 'GridBits', 'LocalTable', 'GridCatalog',
    'GridDecode', 'GridTwo', 'DirectOdd', 'DirectFilter', 'DirectDigit', 'DirectIntegral',
    'CoverPeriod', 'OctahedralSeries', 'SmallTable', 'ReducedResults', 'PaperFinite',
    'DirectRational', 'GridRoots', 'GridIdentity', 'GridNormalize', 'GridArm',
    'GridFiveCheck', 'GridFive', 'GridBox', 'GridPaper', 'GridJoin', 'DirectTensor',
    'DirectTrial', 'DirectTraversal', 'GridAddress', 'GridBranch', 'GridCoefficients',
    'GridFrame', 'GridRoll', 'GridDerivative', 'GridLanes', 'GridPacked', 'GridAssess',
    'GridStates', 'GridExhaust', 'GridSound', 'AuxiliaryPrime', 'SplitTransfer',
    'BinaryDescent', 'GramMoves', 'GramReduce', 'GramBound', 'GramMarkers', 'GramClassify',
    'SmallLocal', 'SmallScale', 'SmallMatrix', 'SmallMarkers', 'SmallPrime',
    'SmallCandidates', 'SmallFactors', 'SplitRows', 'Form436', 'QuaternionOrder',
    'QuaternionShort', 'QuaternionDivisor', 'HamiltonDivisor', 'EisensteinDivisor',
    'IntegralRotations', 'RotationParity', 'FormsEight', 'FormsThree', 'ThreeBases',
    'JonesPallProof', 'SevenGram', 'SevenMatrix', 'SevenMarkers', 'SevenRows',
    'SevenRegular', 'JonesPallTable', 'PadicBridge', 'PaperRegular', 'PaperCover',
    'PaperScale', 'PaperRound', 'PaperGeometry', 'PaperInputs', 'PaperMix', 'SeriesCount',
    'PaperSums', 'PaperLocal', 'PaperTraversal', 'ExtensionAudit',
]


FINAL = ['CompleteSpec', 'Complete', 'CompleteAudit']


def final_names():
    results = re.findall(r'(?m)^theorem ([\w]+)', (HERE / 'Complete.lean').read_text('utf8'))
    claims = re.findall(r'(?m)^def ([\w]+)', (HERE / 'CompleteSpec.lean').read_text('utf8'))
    base.require(len(results) == len(set(results)) == 16 and claims == results, 'Final specification coverage differs')
    expected = ['Octahedral.Grid.all_tiles'] + ['Octahedral.Complete.' + s for s in results]
    audit = re.findall(r'(?m)^#print axioms (\S+)', (HERE / 'CompleteAudit.lean').read_text('utf8'))
    base.require(expected == audit, 'Final audit list differs')
    return expected


def sources():
    base.source_check()
    paper_names()
    polynomial_names()
    for name, digest in VENDOR.items():
        raw = (HERE / 'ThreeSquaresLib' / name).read_bytes().replace(b'\r\n', b'\n')
        base.require(hashlib.sha256(raw).hexdigest() == digest, f'Vendor mismatch at {name}')
    found = {p.relative_to(HERE).as_posix() for p in HERE.rglob('*.lean')}
    base.require(found == {m + '.lean' for m in EXTRA + FINAL + ['grid/Compare']}, 'Unexpected extension sources')
    public = {'ThreeSquares.sum_three_sq_iff'}
    for module in EXTRA + FINAL + ['grid/Compare']:
        body = (HERE / f'{module}.lean').read_text(encoding='utf8')
        base.require(not re.search(r'\b(?:axiom|sorry|admit|native_decide|unsafe|run_tac|ofReduceBool|ofReduceNat|implemented_by|extern)\b', body),
                     f'Unexpected proof primitive in {module}')
        base.require(not re.search(r'(?m)^\s*(?:public\s+)?import\s+(?:Challenge|CompleteSpec)\b', body),
                     f'Statement import in {module}')
        if '/' not in module and module != 'ExtensionAudit' and module not in FINAL:
            ns = re.search(r'(?m)^namespace (\S+)', body)[1]
            public.update(ns + '.' + n for n in re.findall(r'(?m)^theorem ([^\s:({]+)', body))
    names = re.findall(r'(?m)^#print axioms (\S+)', (HERE / 'ExtensionAudit.lean').read_text('utf8'))
    base.require(set(names) == public and len(names) == len(public), 'Incomplete audit list')
    print('SOURCE INVENTORY', len(EXTRA), 'core modules and', len(final_names())-1, 'final results', flush=True)
    return names


def extra_audit(log, names):
    entries = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    base.require([x for x, _ in entries] == names, 'Audit coverage mismatch\n' + log)
    allowed = set(base.CONFIG['permitted_axioms'])
    for name, axioms in entries:
        actual = {s.strip() for s in axioms.split(',') if s.strip()}
        base.require(actual <= allowed, f'Unexpected dependency in {name}: {axioms}')
    print('EXTENSION AXIOM CHECKS', len(entries), flush=True)


PAPER = base.ROOT / 'scripts' / 'PaperAlignment.lean'


def paper_names():
    body = PAPER.read_text(encoding='utf8')
    names = ['Octahedral.PaperAlignment.' + s for s in re.findall(r'(?m)^theorem (\w+)', body)]
    shown = re.findall(r'(?m)^#print axioms (\S+)', body)
    base.require(len(names) == len(set(names)) == 17 and shown == names,
                 'Expected exactly the 17 paper alignment checks')
    base.require(not re.search(r'\b(?:axiom|sorry|admit|native_decide|unsafe|run_tac|ofReduceBool|ofReduceNat|implemented_by|extern)\b', body),
                 'Unexpected primitive in paper comparison')
    base.require(not re.search(r'(?m)^\s*(?:public\s+)?import\s+(?:Complete|GridCertificate|Challenge)\b', body),
                 'The final proof must be separate from the paper comparison')
    return names


def polynomial_names():
    """Keep the division-free statement independent of the proof definitions."""
    folder = base.ROOT / 'scripts'
    statement = (folder / 'PolynomialStatement.lean').read_text('utf8')
    check = (folder / 'PolynomialCheck.lean').read_text('utf8')
    imports = r'(?m)^\s*(?:public\s+)?import\s+(\S+)'
    base.require(re.findall(imports, statement) == ['Init'], 'Unexpected polynomial statement imports')
    base.require(re.findall(imports, check) == ['PolynomialStatement', 'Complete'],
                 'Unexpected polynomial proof imports')
    base.require(not re.search(r'\b(?:axiom|sorry|admit|native_decide|unsafe|run_tac|ofReduceBool|'
                               r'ofReduceNat|implemented_by|extern)\b', statement + check),
                 'Unexpected primitive in polynomial check')
    names = ['PollockPolynomial.' + n for n in ['represents_iff', 'count_iff', 'exactly_iff',
                                               'atMost_iff', 'checked']]
    base.require(['PollockPolynomial.' + n for n in re.findall(r'(?m)^theorem (\w+)', check)] ==
                 re.findall(r'(?m)^#print axioms (\S+)', check) == names,
                 'Polynomial proof inventory differs')
    return names


def polynomial_check(env, tool, out):
    """Build the isolated statement first, then replay its proof from Complete."""
    names = polynomial_names()
    folder = base.ROOT / 'scripts'
    work = out / 'polynomial'
    work.mkdir()
    lean = tool / ('lean' + base.EXE)
    checker = tool / ('leanchecker' + base.EXE)
    isolated = dict(env, LEAN_PATH=str(work))
    linked = dict(env, LEAN_PATH=str(work) + os.pathsep + env['LEAN_PATH'])
    for module, setup in [('PolynomialStatement', isolated), ('PolynomialCheck', linked)]:
        print('COMPILE', module, flush=True)
        log = base.execute([lean, '-j1', '-DElab.async=false', '-R', folder,
                            '-o', work / (module + '.olean'), folder / (module + '.lean')], setup)
        base.require('warning:' not in log and 'error:' not in log, 'Diagnostics in ' + module)
        flags = []
        if module == 'PolynomialStatement':
            base.require(not log.strip(), 'Unexpected statement output')
            flags = ['--fresh']
        else:
            extra_audit(log, names)
            print(log.strip(), flush=True)
        msg = base.execute([checker, '-v', *flags, module], setup)
        want = 'replaying ' + module + (' with --fresh' if flags else '')
        base.require(msg.strip() == want, 'Invalid polynomial replay\n' + msg)
        print(want, flush=True)
    dependency_walk(linked, tool, 'PolynomialCheck', ['PolynomialStatement', 'PolynomialCheck'])
    print('PASS division-free statement, sharp bounds and exception list', flush=True)


def paper_alignment(env, tool, out):
    names = paper_names()
    print('COMPILE PaperAlignment', flush=True)
    log = base.execute([tool / ('lean' + base.EXE), '-j1', '-DElab.async=false', '-R', PAPER.parent,
                        '-o', out / 'PaperAlignment.olean', PAPER], env)
    base.require('warning:' not in log, 'Warnings in the paper comparison\n' + log)
    extra_audit(log, names)
    print(log.strip(), flush=True)
    msg = base.execute([tool / ('leanchecker' + base.EXE), '-v', 'PaperAlignment'], env)
    base.require(msg.strip() == 'replaying PaperAlignment', 'Invalid paper comparison replay\n' + msg)
    print(msg.strip(), flush=True)
    print('PASS paper alignment', len(names), flush=True)


DEPENDENCIES = base.ROOT / 'scripts' / 'CheckDependencies.lean'


def dependency_walk(env, tool, roots, modules, grid=False):
    """Examine the compiled bodies as well as the selected #print axioms lists."""
    names = [m.replace('/', '.') for m in modules]
    requested = list(names)
    if grid:
        requested += ['+grid']
        names += [f'GridPiece{n:04d}' for n in range(1888)] + [f'GridBatch{n:03d}' for n in range(118)]
    print('WALK', roots, flush=True)
    result = base.execute([tool / ('lean' + base.EXE), '-j1', '--run', DEPENDENCIES, roots, *requested], env)
    check_walk(result, names)
    print(result.strip(), flush=True)


def check_walk(result, names):
    entries = re.findall(r'(?m)^MODULE (\S+) (\d+) (\d+)\s*$', result)
    base.require(len(entries) == len(names) and set(n for n, _, _ in entries) == set(names),
                 'Unexpected modules in dependency walk')
    base.require(all(int(cnt) >= int(thms) for _, cnt, thms in entries), 'Bad theorem count')
    reported = re.findall(r'(?m)^USED (\S+)\s*$', result)
    base.require(set(reported) <= set(base.CONFIG['permitted_axioms']), 'Unexpected axiom in closure')
    total = sum(int(c) for _, c, _ in entries)
    size = re.findall(r'(?m)^CLOSURE (\d+) (\d+)\s*$', result)
    base.require(len(size) == 1 and int(size[0][0]) == total and int(size[0][1]) >= total > 0,
                 'Invalid dependency walk total')
    base.require(len(result.splitlines()) == len(entries) + len(reported) + 1, 'Unexpected dependency messages')
    return total, sum(int(n) for _, _, n in entries)


def replay_specs(env, tool):
    """Replay both specification-only modules outside the proof import graph."""
    for mod in ['Challenge', 'CompleteSpec']:
        msg = base.execute([tool / ('leanchecker' + base.EXE), '-v', mod], env)
        base.require(msg.strip() == 'replaying ' + mod, 'Invalid specification replay\n' + msg)
        print(msg.strip(), flush=True)
    print('PASS specification replays', flush=True)


def core_walk(env, tool):
    roots = 'ExtensionAudit,PaperAlignment'
    modules = base.CONFIG['modules'][:-1] + EXTRA + ['CompleteSpec', 'PaperAlignment']
    dependency_walk(env, tool, roots, modules)
    dependency_walk(env, tool, 'Challenge', ['Challenge'])
    print('PASS core dependencies', flush=True)


def finish(env, tool, out):
    lean = tool / ('lean' + base.EXE)
    names = final_names()
    for module in ['Complete', 'CompleteAudit']:
        print('COMPILE', module, flush=True)
        log = base.execute([lean, '-j1', '-DElab.async=false', '-R', HERE, '-o',
                            out / (module + '.olean'), HERE / (module + '.lean')], env)
        base.require('warning:' not in log, f'Warning compiling {module}\n{log}')
        if module == 'CompleteAudit':
            extra_audit(log, names)
            print(log.strip(), flush=True)
    types = base.execute([lean, '-j1', '--run', HERE / 'grid/Compare.lean', *names[1:]], env)
    base.require(types.splitlines() == ['MATCH ' + n for n in names[1:]],
                 'Final theorem types differ\n' + types)
    print(types.strip(), flush=True)
    for mod in ['Complete', 'CompleteAudit']:
        outmsg = base.execute([tool / ('leanchecker' + base.EXE), '-v', mod], env)
        base.require(outmsg.strip() == 'replaying ' + mod, 'Invalid replay ' + mod)
        print(outmsg.strip(), flush=True)
    dependency_walk(env, tool, 'CompleteAudit', ['GridCertificate', 'Complete', 'CompleteAudit'], grid=True)
    print('PASS complete proof with both inputs discharged', flush=True)


def check_paths(log, rows):
    """Reconcile theorem-body references with every batch in the grid report."""
    inputs = ["Bands.all_five", "Mordell.jonesPall", "Complete.cover",
              "Paper.vector_cover", "Grid.all_tiles"]
    main = ["Complete." + name for name in
            ["pollock", "pollock_positive", "optimal_count", "optimal_threshold"]]
    expected = [f"PATH Octahedral.Complete.{root} Octahedral.{name}"
                for root, names in (("manuscript_main", main), ("pollock", inputs),
                                    ("pollock_positive", inputs))
                for name in names]
    forms = [
        "Split.via_1_6_16", "Split.via_1_40_120", "Split.via_1_1_24",
        "Split.via_5_8_40", "Split.row_1_1_16", "Split.from113_1_3_36",
        "Split.row_1_4_36", "Split.row_1_24_72", "Split.row_8_9_24",
        "Split.from336_1_48_144", "Split.row_1_2_32", "Split.via_1_5_40",
        "Split.row_1_5_25", "Split.row_1_8_64",
    ]
    unused = [
        "Seven.regular_1_1_21", "Seven.regular_1_9_21", "Seven.regular_1_12_36",
        "Seven.regular_1_21_21", "Seven.regular_3_3_7", "Seven.regular_3_7_7",
        "Seven.regular_3_7_63",
    ]
    expected.extend(f"PATH Octahedral.{root} Octahedral.{name}"
                    for root, targets in (("Mordell.jonesPall", forms),
                                          ("Seven.tableI_regular", unused))
                    for name in targets)
    records = rows.splitlines()[1:]
    total = 0
    for i in range(118):
        parts = [int(s.split("\t")[3]) for s in records[16*i:16*(i+1)]]
        base.require(len(parts) == 16 and min(parts) >= 8, "Missing slices in grid report")
        expected.append(f"BATCH {i} " + " ".join(map(str, parts)))
        total += sum(parts)
    expected.append(f"GRID 118 1888 15104 {total}")
    base.require(log.splitlines() == expected, "Proof references differ from grid report")
    return total


def proof_paths(env, tool, report):
    path = base.ROOT / 'scripts/CheckProofPaths.lean'
    result = base.execute([tool / ('lean' + base.EXE), '-j1', '--run', path], env)
    total = check_paths(result, report)
    print(result.strip(), flush=True)
    print("PASS proof paths", total, flush=True)


def single_piece(args):
    """Inspect one small part of the computation using only Lean's core library."""
    sys.path.insert(0, str(HERE / 'grid'))
    import assemble
    n = args.piece
    base.require(0 <= n < assemble.pc.N, 'Select a grid piece from 0 to 1887')
    name = assemble.pc.title(n)
    digest = assemble.ledger()[name]
    tool = args.lean_bin
    if tool is None:
        tool = Path(base.execute(['lean', '--print-prefix']).strip()) / 'bin'
    tool = tool.resolve()
    lean = tool / ('lean' + base.EXE)
    version = base.execute([lean, '--version']).strip()
    base.require('version ' + base.CONFIG['lean'] + ',' in version, 'Unexpected Lean: ' + version)
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix='pollock-sample-', dir=args.tmp) as d:
        out = Path(d).resolve()
        grid = out / 'grid'
        assemble.pc.init(grid)
        os.environ.update(LEAN_SYSROOT=str(tool.parent), LEAN_NUM_THREADS='1',
                          PATH=str(tool) + os.pathsep + os.environ['PATH'], LEAN_PATH=str(out),
                          MIMALLOC_PURGE_DELAY='0', TEMP=str(out), TMP=str(out), TMPDIR=str(out))
        for module in ['GridData', 'GridEngine']:
            print('COMPILE', module, flush=True)
            assemble.run(grid, tool, [lean, '-j1', '-DElab.async=false', '-R', HERE, '-o',
                                       out / (module + '.olean'), HERE / (module + '.lean')], HERE)
        cache = args.proof_cache.resolve() if args.proof_cache else grid
        (cache / 'data').mkdir(parents=True, exist_ok=True)
        exe = None if assemble.cached(cache, n, digest) else assemble.prepare_search(grid, tool, args.cc)
        assemble.leaf(n, grid, tool, cache, exe, digest)
        import proof_records
        cut = n * assemble.pc.WIDTH
        record = proof_records.read_piece(grid, n)
        base.require(record[0] == digest, 'Sample source digest mismatch')
        proof_records.observed(grid, name, cut, cut+assemble.pc.WIDTH, *record)
        replay = assemble.run(grid, tool, [tool / ('leanchecker' + base.EXE), '-v', '--fresh', name],
                              grid / 'olean')
        base.require('replaying ' + name + ' with --fresh' in replay, 'Fresh replay missing')
        print(f'PASS {name} fresh replay, tiles [{cut}, {cut+assemble.pc.WIDTH}), SHA-256 {digest}')
        print('Single piece only. The covering argument and final results require --full.')


def check(args):
    names = sources()
    if args.sources_only:
        return
    if args.piece is not None:
        return single_piece(args)
    tool, libs = base.dependencies(args)
    with tempfile.TemporaryDirectory(prefix='pollock-', dir=args.tmp) as d:
        out = Path(d).resolve()
        (out / 'ThreeSquaresLib').mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])),
                   PATH=str(tool) + os.pathsep + os.environ['PATH'],
                   LEAN_SYSROOT=str(tool.parent), LEAN_NUM_THREADS='1',
                   MIMALLOC_PURGE_DELAY='0', TEMP=str(out), TMP=str(out), TMPDIR=str(out))
        lean = tool / ('lean' + base.EXE)
        for folder, modules in [(base.LEAN, base.CONFIG['modules']), (HERE, EXTRA + ['CompleteSpec'])]:
            for module in modules:
                print('COMPILE', module, flush=True)
                log = base.execute([lean, '-j1', '-DElab.async=false', '-R', folder, '-o',
                                    out / (module + '.olean'), folder / (module + '.lean')], env)
                base.require('warning:' not in log, f'Warning compiling {module}\n' + log)
                if module == 'Audit':
                    base.check_axioms(log)
                if module == 'ExtensionAudit':
                    extra_audit(log, names)
        targets = base.SPEC['theorem_names']
        types = base.execute([lean, '-j1', '--run', base.ROOT / 'scripts/CheckTypes.lean', *targets], env)
        base.require(types.splitlines() == ['MATCH ' + n for n in targets], 'Types differ\n' + types)
        print(types.strip(), flush=True)
        print('REPLAY leanchecker -v --fresh ExtensionAudit', flush=True)
        replay = base.execute([tool / ('leanchecker' + base.EXE), '-v', '--fresh', 'ExtensionAudit'], env)
        base.require('replaying ExtensionAudit with --fresh' in replay, 'Missing replay marker')
        print('PASS core proof replay up to the tile obligation', flush=True)
        paper_alignment(env, tool, out)
        core_walk(env, tool)
        replay_specs(env, tool)
        if not args.full:
            print('Grid certificate and final conclusions require --full.', flush=True)
            return
        sys.path.insert(0, str(HERE / 'grid'))
        import assemble
        grid = out / 'grid'
        # Keep Lean and C subprocesses in this fresh workspace.
        os.environ.update(env)
        # The generated proofs import only GridEngine, GridData and Init.
        # Avoid searching every Mathlib file for each leanchecker invocation.
        os.environ['LEAN_PATH'] = str(out)
        assemble.full(grid, tool, args.jobs, args.proof_cache, args.cc)
        import proof_records
        report = proof_records.collect(grid)
        print('PASS source templates and grid logs', flush=True)
        if args.grid_report:
            with args.grid_report.open('xb') as file:
                file.write(report)
        if args.fresh_batches:
            import fresh_batches
            extra = fresh_batches.full(grid, tool, args.jobs, report)
            with args.fresh_batches.open('xb') as file:
                file.write(extra)
        env['LEAN_PATH'] = str(grid / 'olean') + os.pathsep + env['LEAN_PATH']
        finish(env, tool, out)
        proof_paths(env, tool, report.decode('ascii'))
        polynomial_check(env, tool, out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib', type=Path, default=base.LEAN / '.lake/packages/mathlib')
    parser.add_argument('--packages', type=Path)
    parser.add_argument('--lean-bin', type=Path)
    parser.add_argument('--tmp', type=Path, help='Existing writable temporary parent directory')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--sources-only', action='store_true')
    mode.add_argument('--piece', type=int, metavar='N',
                      help='Generate and replay one grid piece (0 to 1887). Does not require Mathlib.')
    mode.add_argument('--full', action='store_true', help='Generate and verify the full grid and final theorems')
    parser.add_argument('--jobs', type=int, default=1, help='Simultaneous grid checks in full mode')
    parser.add_argument('--cc', help='C11 compiler with __int128 support. Defaults to the pinned leanc')
    parser.add_argument('--proof-cache', type=Path,
                        help='Keep compressed Lean source under DIR/data for reuse. No compiled files are reused.')
    parser.add_argument('--grid-report', type=Path,
                        help='Save the grid replay report in a new TSV file (only with --full)')
    parser.add_argument('--fresh-batches', type=Path, metavar='TSV',
                        help='Also replay each batch from an empty environment and save a new TSV file')
    args = parser.parse_args()
    if args.fresh_batches and (not args.full or args.fresh_batches.exists() or
                               not args.fresh_batches.parent.is_dir() or
                               (args.grid_report and args.fresh_batches.resolve() == args.grid_report.resolve())):
        parser.error('--fresh-batches requires --full and a distinct new file in an existing directory')
    if args.grid_report and (not args.full or args.grid_report.exists() or not args.grid_report.parent.is_dir()):
        parser.error('--grid-report requires --full and a new file in an existing directory')
    if args.jobs < 1 or not __debug__:
        parser.error('enable Python assertions and select a positive job count')
    check(args)
