/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.PDG.MassWidth

/-!
# The 2026 mass-and-width file: the elementary particles

The data lines of `mass_width_2026.txt` for the elementary particles (lines 1–17 of its 232 data
lines), carried verbatim and as the rows of `PDG.MassWidth.Row` they denote, with the
kernel-checked theorem that parsing each line gives its row. The provenance of the file and the
assembled table are in `EpsilonEridani.Particles.PDG.Edition2026.MassWidth.Table`.

The data are those of the Particle Data Group, F. Takahashi et al., *Review of Particle Physics*,
Int. J. Mod. Phys. A **41**, 2630011 (2026), from the file
<https://pdg.lbl.gov/2026/mcdata/mass_width_2026.txt>, reproduced under the
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) licence.
-/

@[expose] public section

namespace EpsilonEridani.Particles.PDG.Edition2026

open MassWidth (Row parseLine)

/-- The data lines of `mass_width_2026.txt` for the elementary particles, verbatim and in the
file's order. Each line is split after its column 70 to respect the line-length limit. -/
def elementaryMassWidthLines : List String := [
  "      21                          0.E+00            +0.0E+00 -0.0E+00 " ++
    " 0.E+00            +0.0E+00 -0.0E+00 g                   0",
  "      22                          0.E+00            +0.0E+00 -0.0E+00 " ++
    " 0.E+00            +0.0E+00 -0.0E+00 gamma               0",
  "      24                          8.0362E+01        +8.0E-03 -8.0E-03 " ++
    " 2.14E+00          +5.0E-02 -5.0E-02 W                   +",
  "      23                          9.11879E+01       +2.0E-03 -2.0E-03 " ++
    " 2.4955E+00        +2.3E-03 -2.3E-03 Z                   0",
  "      25                          1.2513E+02        +1.1E-01 -1.1E-01 " ++
    " 3.0E-03           +1.5E-03 -7.0E-04 H                   0",
  "      11                          5.1099895069E-04  +1.6E-13 -1.6E-13 " ++
    " 0.E+00            +0.0E+00 -0.0E+00 e                   -",
  "      12                                                              " ++
    "                                     nu(e)               0      ",
  "      13                          1.056583755E-01   +2.3E-09 -2.3E-09 " ++
    " 2.9959836E-19     +3.0E-25 -3.0E-25 mu                  -",
  "      14                                                              " ++
    "                                     nu(mu)              0",
  "      15                          1.77693E+00       +9.0E-05 -9.0E-05 " ++
    " 2.267E-12         +4.0E-15 -4.0E-15 tau                 -",
  "      16                                                              " ++
    "                                     nu(tau)             0",
  "       2                          2.16E-03          +7.0E-05 -7.0E-05 " ++
    "                                     u                +2/3",
  "       1                          4.70E-03          +7.0E-05 -7.0E-05 " ++
    "                                     d                -1/3",
  "       3                          9.29E-02          +7.0E-04 -7.0E-04 " ++
    "                                     s                -1/3",
  "       4                          1.273E+00         +5.0E-03 -5.0E-03 " ++
    "                                     c                +2/3",
  "       5                          4.186E+00         +6.0E-03 -6.0E-03 " ++
    "                                     b                -1/3",
  "       6                          1.7260E+02        +2.7E-01 -2.7E-01 " ++
    " 1.42E+00          +1.9E-01 -1.5E-01 t                +2/3"]

/-- The rows of the data lines for the elementary particles, in the order of
`elementaryMassWidthLines`. -/
def elementaryMassWidthRows : List Row := [
  ⟨[21], some (.mk ⟨0, 0⟩ ⟨0, -1⟩ ⟨0, -1⟩), some (.mk ⟨0, 0⟩ ⟨0, -1⟩ ⟨0, -1⟩), "g".toList, [0]⟩,
  ⟨[22], some (.mk ⟨0, 0⟩ ⟨0, -1⟩ ⟨0, -1⟩),
    some (.mk ⟨0, 0⟩ ⟨0, -1⟩ ⟨0, -1⟩), "gamma".toList, [0]⟩,
  ⟨[24], some (.mk ⟨80362, -3⟩ ⟨80, -4⟩ ⟨80, -4⟩),
    some (.mk ⟨214, -2⟩ ⟨50, -3⟩ ⟨50, -3⟩), "W".toList, [3]⟩,
  ⟨[23], some (.mk ⟨911879, -4⟩ ⟨20, -4⟩ ⟨20, -4⟩),
    some (.mk ⟨24955, -4⟩ ⟨23, -4⟩ ⟨23, -4⟩), "Z".toList, [0]⟩,
  ⟨[25], some (.mk ⟨12513, -2⟩ ⟨11, -2⟩ ⟨11, -2⟩),
    some (.mk ⟨30, -4⟩ ⟨15, -4⟩ ⟨70, -5⟩), "H".toList, [0]⟩,
  ⟨[11], some (.mk ⟨51099895069, -14⟩ ⟨16, -14⟩ ⟨16, -14⟩),
    some (.mk ⟨0, 0⟩ ⟨0, -1⟩ ⟨0, -1⟩), "e".toList, [-3]⟩,
  ⟨[12], none, none, "nu(e)".toList, [0]⟩,
  ⟨[13], some (.mk ⟨1056583755, -10⟩ ⟨23, -10⟩ ⟨23, -10⟩),
    some (.mk ⟨29959836, -26⟩ ⟨30, -26⟩ ⟨30, -26⟩), "mu".toList, [-3]⟩,
  ⟨[14], none, none, "nu(mu)".toList, [0]⟩,
  ⟨[15], some (.mk ⟨177693, -5⟩ ⟨90, -6⟩ ⟨90, -6⟩),
    some (.mk ⟨2267, -15⟩ ⟨40, -16⟩ ⟨40, -16⟩), "tau".toList, [-3]⟩,
  ⟨[16], none, none, "nu(tau)".toList, [0]⟩,
  ⟨[2], some (.mk ⟨216, -5⟩ ⟨70, -6⟩ ⟨70, -6⟩), none, "u".toList, [2]⟩,
  ⟨[1], some (.mk ⟨470, -5⟩ ⟨70, -6⟩ ⟨70, -6⟩), none, "d".toList, [-1]⟩,
  ⟨[3], some (.mk ⟨929, -4⟩ ⟨70, -5⟩ ⟨70, -5⟩), none, "s".toList, [-1]⟩,
  ⟨[4], some (.mk ⟨1273, -3⟩ ⟨50, -4⟩ ⟨50, -4⟩), none, "c".toList, [2]⟩,
  ⟨[5], some (.mk ⟨4186, -3⟩ ⟨60, -4⟩ ⟨60, -4⟩), none, "b".toList, [-1]⟩,
  ⟨[6], some (.mk ⟨17260, -2⟩ ⟨27, -2⟩ ⟨27, -2⟩),
    some (.mk ⟨142, -2⟩ ⟨19, -2⟩ ⟨15, -2⟩), "t".toList, [2]⟩]

/-- Parsing each data line for the elementary particles gives its row. -/
theorem map_parseLine_elementaryMassWidthLines :
    elementaryMassWidthLines.map (fun l => parseLine l.toList) =
      elementaryMassWidthRows.map some := by
  decide +kernel

end EpsilonEridani.Particles.PDG.Edition2026
