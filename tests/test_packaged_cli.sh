#!/bin/sh
set -eu

command -v uv >/dev/null
command -v swipl >/dev/null

project_dir=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT HUP INT TERM

uv build --wheel --out-dir "$fixture/dist" "$project_dir"
wheel=$(find "$fixture/dist" -name 'petta-*.whl' -print -quit)
uv venv "$fixture/venv"
uv pip install --python "$fixture/venv/bin/python" --no-deps "$wheel"
test -x "$fixture/venv/bin/petta"

mkdir "$fixture/unrelated cwd"
printf '!(+ 1 1)\n' > "$fixture/basic.metta"
printf '!(import! &self (library lib_import))\n' > "$fixture/import.metta"
printf '!(import! &self (library lib_roman))\n!(map-flat (+ 1) (1 2 3))\n' \
    > "$fixture/roman.metta"

cat > "$fixture/closure.metta" <<'METTA'
(: add-to (-> Number (-> Number Number)))
(= (add-to $k) (|-> ($x) (let $y (+ $k $x) $y)))
!(let $f (add-to 7) (Both ($f 1) ($f 2)))
METTA

(
    cd "$fixture/unrelated cwd"
    unset PETTA_PATH
    "$fixture/venv/bin/petta" --silent "$fixture/basic.metta" > "$fixture/basic.log"
    "$fixture/venv/bin/petta" --silent "$fixture/import.metta" > "$fixture/import.log"
    "$fixture/venv/bin/petta" --silent "$fixture/roman.metta" > "$fixture/roman.log"
    "$fixture/venv/bin/petta" --silent "$fixture/closure.metta" > "$fixture/closure.log"
)

grep -Fxq '2' "$fixture/basic.log"
grep -Fq '(2 3 4)' "$fixture/roman.log"

grep -Fxq '(Both 8 9)' "$fixture/closure.log"

echo "packaged petta CLI tests passed"
