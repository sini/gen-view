# THE PROCESS PLANE: counted cells, each evaluated in its OWN evaluator process so that the
# evaluator's counters (`NIX_SHOW_STATS`) describe one fixture (`tests-process-cells.nix`). A count
# is a verdict only for the evaluator that computed it, so this is a program under the column's
# `nix-instantiate`, never a sandboxed check. Locally:
#   nix develop ./ci --command ci --tests-process
#
# What it pins: the cost of letting every admitted route compete.
# - `diamonds-<k>`: k stacked diamonds, 2^k routes to one datum. A factor of route length added per
#   route shows here, so there are two depths;
# - `data-<k>`: what 15 more data at the last join cost, at 2^8 and 2^10 routes. The data at a scope
#   share their routes' competition, and what is left is one `keyOf` call for each route and datum:
#   the increment is LINEAR IN THE ROUTES, and that is the admitted cost;
# - `roles`: what 48 more roles cost on the includes shape, twice what 24 more do in thunks (linear in
#   the routes that reach a node);
# - `dense-<k>`: `shadowed` read on k diamonds with content at every scope, at four depths. The
#   attribution goes down the prefixes of the reported losing routes only; going down every route's
#   adds a factor of route length, which shows as an excess that grows with depth;
# - `line-<L>`: `shadowed` read behind a line of L scopes every route takes, at two lengths, with a
#   datum at each scope, so that one route ends at each and every route is read there;
# - `bare-128`: the same line without data. No route parts on it, so each of its
#   steps costs a route one comparison and no record;
# - `open-6`: 1,093 routes, all visible, in two path-language states: the most a view keeps.
# - `beaten-<R>`: visible items whose first class of scope and state is beaten, at four sizes: the
#   nearest arrivals compete among themselves once more, to place the items. The cost is linear in
#   the roles;
# Thunks, calls and bytes each stand under a ceiling: the greatest reading among the evaluators that
# share it, plus two per cent. Lix counts the same values in fewer bytes, so it has ceilings of its
# own: under a shared one a control would pass there. Each part runs beside a live control, a patched copy of lib/ (each patch
# asserted to land once) that gives the same answers and must read above all three of its ceilings:
# - `lib-spelled` rebuilds the step prefix at every step, a cost of route length SQUARED: against
#   `diamonds` at both depths, `dense` at all four, `line` at both lengths and `open-6`;
# - `lib-stepwise` crosses a shared stretch one step at a time for every route: against `bare-128`;
# - `lib-recompeted` holds that second competition once for each class that needs it: against `beaten`
#   at all four sizes;
# - `lib-unfollowed` sends the attribution down every prefix: against `dense` at all four;
# - `lib-datum` sends every datum's own copy of a route down the descent: against `data` at both;
# - `lib-alone` keeps descending, step by step, with a route that has no rival left: against `roles`.
{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    {
      apps.tests-process.meta.description = "the competition step's counted cells, one evaluator process each";
      apps.tests-process.program = pkgs.writeShellScriptBin "tests-process" ''
        set -e
        export PATH=${
          pkgs.lib.makeBinPath [
            pkgs.coreutils
            pkgs.gnugrep
            pkgs.gnused
            pkgs.jq
          ]
        }:$PATH
        cells=${./tests-process-cells.nix} libSrc=${../lib}
        # <family>/<part> -> thunks calls bytes
        declare -A ceiling=(
          [nix/diamonds-8]="137393 108552 6793837"
          [nix/diamonds-10]="561877 450931 28109454"
          [nix/data-8]="8670 12628 491175"
          [nix/data-10]="32171 47879 1807220"
          [nix/roles]="102914 84697 5123942"
          [nix/dense-6]="52498 42021 2591706"
          [nix/dense-8]="207960 170352 10256035"
          [nix/dense-10]="888304 741403 44513445"
          [nix/dense-12]="3856131 3271131 196223773"
          [nix/line-32]="143390 125909 7202424"
          [nix/line-128]="478454 445949 25144796"
          [nix/bare-128]="236154 292130 14974751"
          [nix/open-6]="275387 225284 13366790"
          [nix/beaten-12]="66260 58783 3471256"
          [nix/beaten-24]="93038 80480 4798325"
          [nix/beaten-48]="145855 122824 7416820"
          [nix/beaten-96]="251056 206617 12633100"
          [lix/diamonds-8]="137393 108618 4129213"
          [lix/diamonds-10]="561877 451047 17477763"
          [lix/data-8]="8670 12575 344559"
          [lix/data-10]="32171 47826 1284606"
          [lix/roles]="102914 85199 2971333"
          [lix/dense-6]="52502 42045 1506917"
          [lix/dense-8]="207960 170418 6151618"
          [lix/dense-10]="888325 741559 27116793"
          [lix/dense-12]="3856123 3271136 121019518"
          [lix/line-32]="143335 125849 4364693"
          [lix/line-128]="478744 446876 15656517"
          [lix/bare-128]="236183 292534 10221427"
          [lix/open-6]="275436 225360 7908786"
          [lix/beaten-12]="66278 58629 1999847"
          [lix/beaten-24]="93048 80246 2761239"
          [lix/beaten-48]="145998 122808 4265411"
          [lix/beaten-96]="252105 208215 7278913"
        )
        case $(nix-instantiate --version | sed -n 1p) in
          *Lix*) family=lix ;;
          *) family=nix ;;
        esac
        srcs=(
          --argstr preludeSrc ${inputs.gen-prelude}
          --argstr graphSrc ${inputs.gen-graph}
          --argstr scopeSrc ${inputs.gen-scope}
          --argstr identitySrc ${inputs.gen-scope.inputs.gen-identity}
          --argstr algebraSrc ${inputs.gen-scope.inputs.gen-algebra}
        )
        TMPDIR=$(mktemp -d)
        export TMPDIR
        trap 'rm -rf "$TMPDIR"' EXIT
        cd "$TMPDIR"
        echo "evaluator: $(nix-instantiate --version | sed -n 1p)"
        # shellcheck disable=SC1091
        source ${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
        serialEvalOptions "$(command -v nix-instantiate)" || {
          echo "tests-process: CONTROL FAILED: the serial options of $(command -v nix-instantiate) could not be resolved" >&2
          exit 2
        }
        echo "tests-process: serial options: ''${SERIAL_EVAL[*]:-(none)}"
        export NIX_STATE_DIR=$TMPDIR/nix-state NIX_LOG_DIR=$TMPDIR/nix-log
        ran=0
        die() {
          echo "tests-process: FAILED at cell $1: $2" >&2
          exit 1
        }
        # <arm> <libdir> <value>: one counted process, exit 0 and the hand-derived value required.
        # Leaves the thunks, calls and attributed bytes (envs list sets values symbols) in t, c, b. A
        # stats file without a counter is a broken instrument and dies as one, never a zero.
        counted() {
          local rc=0
          rm -f "$TMPDIR/stats"
          val=$(NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats" nix-instantiate "''${SERIAL_EVAL[@]}" --eval --strict --readonly-mode \
            --argstr arm "$1" --argstr libSrc "$2" "''${srcs[@]}" "$cells" 2> "$TMPDIR/err") || rc=$?
          ran=$((ran + 1))
          [ "$rc" -eq 0 ] || die "$1" "expected exit 0, got $rc: $(grep -m1 'error:' "$TMPDIR/err" || true)"
          [ "$val" = "$3" ] || die "$1" "expected value $3, got '$val'"
          t=$(jq -e '.nrThunks | numbers' "$TMPDIR/stats") || die "$1" "no nrThunks in the stats: cannot measure"
          c=$(jq -e '.nrFunctionCalls | numbers' "$TMPDIR/stats") || die "$1" "no nrFunctionCalls in the stats: cannot measure"
          b=$(jq -e '[.envs.bytes, .list.bytes, .sets.bytes, .values.bytes, .symbols.bytes] | map(numbers) | if length == 5 then add else error("missing") end' "$TMPDIR/stats") \
            || die "$1" "an attributed-bytes field is absent from the stats: cannot measure"
          echo "$1 (''${2##*/}): thunks $t calls $c bytes $b"
        }
        # Each reading below leaves one part's thunks, calls and bytes in t, c, b.
        diamonds() { counted "diamonds-$1-1" "$2" 1; }
        dense() { counted "dense-$1" "$2" $((3 * $1)); }
        line() { counted "line-$1" "$2" $((18 + $1)); }
        beaten() { counted "beaten-$1" "$2" $((80 + $1 / 2)); }
        bare() { counted "bare-$1" "$2" 16; }
        open() { counted "open-$1" "$2" "$1"; }
        data() {
          counted "diamonds-$1-1" "$2" 1
          local t0=$t c0=$c b0=$b
          counted "diamonds-$1-16" "$2" 16
          t=$((t - t0)) c=$((c - c0)) b=$((b - b0))
        }
        roles() { # <ignored> <libdir>
          counted includes-24 "$2" 80
          local t0=$t
          counted includes-48 "$2" 80
          local t1=$t c1=$c b1=$b
          counted includes-96 "$2" 80
          [ $((t - t1)) -eq $((2 * (t1 - t0))) ] || die roles "48 more roles do not cost twice what 24 more do: $t0 / $t1 / $t thunks"
          t=$((t - t1)) c=$((c - c1)) b=$((b - b1))
        }
        # <part> <libdir>: read one part and its ceilings.
        part() {
          local size=''${1##*-}
          "''${1%%-*}" "$size" "$2"
          read -r ct cc cb <<< "''${ceiling[$family/$1]}"
          echo "part $1 (''${2##*/}): thunks $t calls $c bytes $b; ceilings $ct $cc $cb"
        }
        under() {
          part "$1" "$libSrc"
          [ "$t" -le "$ct" ] || die "$1" "$t thunks, above the ceiling $ct"
          [ "$c" -le "$cc" ] || die "$1" "$c calls, above the ceiling $cc"
          [ "$b" -le "$cb" ] || die "$1" "$b bytes, above the ceiling $cb"
        }
        # Every counter ABOVE its ceiling, or the ceiling does not discriminate.
        above() {
          part "$1" "$2"
          [ "$t" -gt "$ct" ] && [ "$c" -gt "$cc" ] && [ "$b" -gt "$cb" ] \
            || die "$1" "the control ''${2##*/} reads $t / $c / $b, not above the ceilings $ct / $cc / $cb"
        }
        # <name> <old> <new>: patch the copy's relation.nix; the line to patch must be there exactly once.
        patched() {
          [ -d "$1" ] || { cp -r "$libSrc" "$1"; chmod -R u+w "$1"; }
          [ "$(grep -cF -- "$2" "$1/relation.nix" || true)" = 1 ] || die "$1" "the text to patch is not present exactly once: $2"
          text=$(<"$1/relation.nix")
          printf '%s\n' "''${text/"$2"/"$3"}" > "$1/relation.nix"
          [ "$(grep -cF -- "$3" "$1/relation.nix" || true)" = 1 ] || die "$1" "the patch did not land"
        }

        parts=(diamonds-8 diamonds-10 data-8 data-10 roles dense-6 dense-8 dense-10 dense-12 line-32 line-128 bare-128 open-6 beaten-12 beaten-24 beaten-48 beaten-96)
        for x in "''${parts[@]}"; do under "$x"; done

        patched lib-spelled 'builtins.groupBy (symbolAt depth)' \
          'builtins.groupBy (r: attrKey (builtins.toJSON (builtins.genList (i: if i == length r.path then null else builtins.elemAt r.path i) (depth + 1))))'
        for x in diamonds-8 diamonds-10 dense-6 dense-8 dense-10 dense-12 line-32 line-128 open-6; do above "$x" "$PWD/lib-spelled"; done

        patched lib-unfollowed '(filter (g: builtins.any isReported g.routes))' '(every: every)'
        for x in dense-6 dense-8 dense-10 dense-12; do above "$x" "$PWD/lib-unfollowed"; done

        patched lib-datum 'routesOf = map (x: {' \
          'routesOf = concatMap (x: map (e: { name = "''${x.name}/''${e.key}"; inherit (x.value) path; }) x.entries); perRoute = map (x: {'
        patched lib-datum 'standing ? ''${x.name}' 'standing ? "''${x.name}/''${(head x.entries).key}"'
        for x in data-8 data-10; do above "$x" "$PWD/lib-datum"; done

        patched lib-stepwise 'if agree depth then' 'if false then'
        for x in bare-128; do above "$x" "$PWD/lib-stepwise"; done

        patched lib-recompeted 'x: grp.survives x || among x;' \
          'x: grp.survives x || unbeatenAmong (routesOf (filter (y: names ? ''${y.name}) grp.members)) x;'
        for x in beaten-12 beaten-24 beaten-48 beaten-96; do above "$x" "$PWD/lib-recompeted"; done

        patched lib-alone 'length g.routes > 1' 'g.routes != [ ]'
        patched lib-alone 'if agree depth then' 'if false then'
        above roles "$PWD/lib-alone"

        [ "$ran" = 46 ] || die runner "expected 46 evaluations, ran $ran"
        echo "tests-process: $ran cells, every exit read, every counter present"
      '';
    };
}
