"""Check the first-use and display order for CALIPSE's numbered objects."""

from pathlib import Path
import re
import sys

source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("technometrics") / "manuscript.md"
text = source.read_text()
sections = re.findall(r"^## (\d+)\.", text, re.M)
assert [int(i) for i in sections] == list(range(1, len(sections) + 1))

captions = list(re.finditer(r"^\*(Figure|Table) (\d+)\. (.*)\*$", text, re.M))
for kind in ("Figure", "Table"):
    first_use = {}
    seen_panels = {}
    for match in re.finditer(rf"\b{kind} (\d+)([a-z])?(?:[–-]([a-z]))?(?=[\s.,;:)])", text):
        if any(c.start() < match.start() < c.end() for c in captions):
            continue
        number = int(match[1])
        first_use.setdefault(number, match.start())
        if match[2]:
            last = match[3] or match[2]
            assert match[2] <= last
            panels = seen_panels.setdefault(number, {})
            for ordinal in range(ord(match[2]), ord(last) + 1):
                panels.setdefault(chr(ordinal), None)
    displays = [c for c in captions if c[1] == kind]
    numbers = [int(c[2]) for c in displays]
    assert numbers == list(range(1, len(numbers) + 1)) == list(first_use)
    for display in displays:
        number = int(display[2])
        assert first_use[number] < display.start()
        display_panels = list(dict.fromkeys(re.findall(r"\(([a-z])\)", display[3])))
        if display_panels:
            assert display_panels == sorted(display_panels)
            assert display_panels == list(seen_panels[number])
print("Ascending section, figure, panel and table first-use order verified.")
