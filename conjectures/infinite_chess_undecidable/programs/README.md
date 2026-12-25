# The programs that built the position

They are not part of the proof: Lean checks what they wrote. They are here so that everything can be made again.

| Folder | What it holds |
|---|---|
| `queens/` | the single pieces: corridors, turns, join, fork, crossings, and the rooms for the two queens, as small text files (walls, the king's way, the knights) |
| `check/` | the programs that searched the walls and tested the pieces. `xs.cpp` is the exact search: a SAT solver (CaDiCaL) proposes all walls at once, the game is played with them, and every leak becomes a new condition |
| `floor/` | the programs that join the pieces to the 16 floors (`units.py`, `comp.py`, `kit.py`, `router.py`, `easy.py`, `floors.py`), test White's way (`white.py`) and Black's answers (`floor.cpp`), and write the Lean files (`export.py`, `conv.py`, `whole.py`) |
| `floor/out/` | the 16 finished floors: `NAME.fl.gz` is the picture with White's ways, `NAME.tab.gz` the table of Black's answers |

To write the Lean files of the floors again (about four minutes; needs Python 3 and a C++ compiler): unpack `floor/out/*.gz` into a folder `X`, then in `floor/`

```
OUT=X/ python3 export.py T_yz F_xz T_xp F_xm T_ym T_last T_loopS T_loopE F_last F_mate F_loopS F_loopE F_blockS F_blockE F_yp mid
python3 whole.py
```

This writes `FBase.lean`, `FLib.lean`, `FPlan*.lean`, the files of the 16 floors and `Proof.lean` two folders up. The text is the same every time. Where a Lean file says `code/floor/`, it means the folder `floor/` here.

A `.fl` file lists the rows of a floor from the lowest to the highest: `p n b r` are Black's pawns, knights, bishops and rooks, `P N` White's pawns and knights, `.` is empty.
