/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.PDG.MassWidth

/-!
# The 2026 mass-and-width file: the charmonium and bottomonium states

The data lines of `mass_width_2026.txt` for the charmonium and bottomonium states (lines 114–144 of
its 232 data lines), carried verbatim and as the rows of `PDG.MassWidth.Row` they denote, with the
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

/-- The data lines of `mass_width_2026.txt` for the charmonium and bottomonium states, verbatim and
in the file's order. Each line is split after its column 70 to respect the line-length limit. -/
def quarkoniumMassWidthLines : List String := [
  "     441                          2.98409E+00       +3.0E-04 -3.0E-04 " ++
    " 3.00E-02          +5.0E-04 -5.0E-04 eta(c)(1S)          0",
  "     443                          3.096900E+00      +6.0E-06 -6.0E-06 " ++
    " 9.26E-05          +1.7E-06 -1.7E-06 J/psi(1S)           0",
  "   10441                          3.41550E+00       +1.9E-04 -1.9E-04 " ++
    " 1.240E-02         +2.7E-04 -2.7E-04 chi(c0)(1P)         0",
  "   20443                          3.51067E+00       +5.0E-05 -5.0E-05 " ++
    " 8.2E-04           +4.0E-05 -4.0E-05 chi(c1)(1P)         0",
  "   10443                          3.52537E+00       +1.4E-04 -1.4E-04 " ++
    " 7.8E-04           +2.8E-04 -2.8E-04 h(c)(1P)            0",
  "     445                          3.55617E+00       +7.0E-05 -7.0E-05 " ++
    " 1.94E-03          +9.0E-05 -9.0E-05 chi(c2)(1P)         0",
  "  100441                          3.6378E+00        +6.0E-04 -6.0E-04 " ++
    " 1.16E-02          +1.4E-03 -1.4E-03 eta(c)(2S)          0",
  "  100443                          3.686097E+00      +1.1E-05 -1.1E-05 " ++
    " 2.93E-04          +9.0E-06 -9.0E-06 psi(2S)             0",
  "   30443                          3.7737E+00        +7.0E-04 -7.0E-04 " ++
    " 2.72E-02          +1.0E-03 -1.0E-03 psi(3770)           0",
  "  100445                          3.9225E+00        +1.0E-03 -1.0E-03 " ++
    " 3.52E-02          +2.2E-03 -2.2E-03 chi(c2)(3930)       0",
  " 9000443                          4.040E+00         +4.0E-03 -4.0E-03 " ++
    " 8.5E-02           +1.2E-02 -1.2E-02 psi(4040)           0",
  " 9010443                          4.191E+00         +5.0E-03 -5.0E-03 " ++
    " 6.9E-02           +1.0E-02 -1.0E-02 psi(4160)           0",
  " 9020443                          4.415E+00         +5.0E-03 -5.0E-03 " ++
    " 1.10E-01          +1.3E-02 -1.3E-02 psi(4415)           0",
  "     551                          9.3987E+00        +2.0E-03 -2.0E-03 " ++
    " 1.0E-02           +5.0E-03 -4.0E-03 eta(b)(1S)          0",
  "     553                          9.46040E+00       +1.0E-04 -1.0E-04 " ++
    " 5.40E-05          +1.3E-06 -1.3E-06 Upsilon(1S)         0",
  "   10551                          9.8594E+00        +5.0E-04 -5.0E-04 " ++
    "                                     chi(b0)(1P)         0",
  "   20553                          9.8928E+00        +4.0E-04 -4.0E-04 " ++
    "                                     chi(b1)(1P)         0",
  "   10553                          9.8993E+00        +8.0E-04 -8.0E-04 " ++
    "                                     h(b)(1P)            0",
  "     555                          9.9122E+00        +4.0E-04 -4.0E-04 " ++
    "                                     chi(b2)(1P)         0",
  "  100553                          1.00234E+01       +5.0E-04 -5.0E-04 " ++
    " 3.20E-05          +2.6E-06 -2.6E-06 Upsilon(2S)         0",
  "   20555                          1.01637E+01       +1.4E-03 -1.4E-03 " ++
    "                                     Upsilon(2)(1D)      0",
  "  110551                          1.02325E+01       +6.0E-04 -6.0E-04 " ++
    "                                     chi(b0)(2P)         0",
  "  120553                          1.02555E+01       +5.0E-04 -5.0E-04 " ++
    "                                     chi(b1)(2P)         0",
  "  110553                          1.02598E+01       +1.2E-03 -1.2E-03 " ++
    "                                     h(b)(2P)            0",
  "  100555                          1.02686E+01       +5.0E-04 -5.0E-04 " ++
    "                                     chi(b2)(2P)         0",
  "  200553                          1.03551E+01       +5.0E-04 -5.0E-04 " ++
    " 2.03E-05          +1.9E-06 -1.9E-06 Upsilon(3S)         0",
  "  220553                          1.05134E+01       +7.0E-04 -7.0E-04 " ++
    "                                     chi(b1)(3P)         0",
  "  200555                          1.05240E+01       +8.0E-04 -8.0E-04 " ++
    "                                     chi(b2)(3P)         0",
  "  300553                          1.05794E+01       +1.2E-03 -1.2E-03 " ++
    " 2.05E-02          +2.5E-03 -2.5E-03 Upsilon(4S)         0",
  " 9000553                          1.08852E+01       +2.6E-03 -1.6E-03 " ++
    " 3.7E-02           +4.0E-03 -4.0E-03 Upsilon(10860)      0",
  " 9010553                          1.1000E+01        +4.0E-03 -4.0E-03 " ++
    " 2.4E-02           +8.0E-03 -6.0E-03 Upsilon(11020)      0"]

/-- The rows of the data lines for the charmonium and bottomonium states, in the order of
`quarkoniumMassWidthLines`. -/
def quarkoniumMassWidthRows : List Row := [
  ⟨[441], some (.mk ⟨298409, -5⟩ ⟨30, -5⟩ ⟨30, -5⟩),
    some (.mk ⟨300, -4⟩ ⟨50, -5⟩ ⟨50, -5⟩), "eta(c)(1S)".toList, [0]⟩,
  ⟨[443], some (.mk ⟨3096900, -6⟩ ⟨60, -7⟩ ⟨60, -7⟩),
    some (.mk ⟨926, -7⟩ ⟨17, -7⟩ ⟨17, -7⟩), "J/psi(1S)".toList, [0]⟩,
  ⟨[10441], some (.mk ⟨341550, -5⟩ ⟨19, -5⟩ ⟨19, -5⟩),
    some (.mk ⟨1240, -5⟩ ⟨27, -5⟩ ⟨27, -5⟩), "chi(c0)(1P)".toList, [0]⟩,
  ⟨[20443], some (.mk ⟨351067, -5⟩ ⟨50, -6⟩ ⟨50, -6⟩),
    some (.mk ⟨82, -5⟩ ⟨40, -6⟩ ⟨40, -6⟩), "chi(c1)(1P)".toList, [0]⟩,
  ⟨[10443], some (.mk ⟨352537, -5⟩ ⟨14, -5⟩ ⟨14, -5⟩),
    some (.mk ⟨78, -5⟩ ⟨28, -5⟩ ⟨28, -5⟩), "h(c)(1P)".toList, [0]⟩,
  ⟨[445], some (.mk ⟨355617, -5⟩ ⟨70, -6⟩ ⟨70, -6⟩),
    some (.mk ⟨194, -5⟩ ⟨90, -6⟩ ⟨90, -6⟩), "chi(c2)(1P)".toList, [0]⟩,
  ⟨[100441], some (.mk ⟨36378, -4⟩ ⟨60, -5⟩ ⟨60, -5⟩),
    some (.mk ⟨116, -4⟩ ⟨14, -4⟩ ⟨14, -4⟩), "eta(c)(2S)".toList, [0]⟩,
  ⟨[100443], some (.mk ⟨3686097, -6⟩ ⟨11, -6⟩ ⟨11, -6⟩),
    some (.mk ⟨293, -6⟩ ⟨90, -7⟩ ⟨90, -7⟩), "psi(2S)".toList, [0]⟩,
  ⟨[30443], some (.mk ⟨37737, -4⟩ ⟨70, -5⟩ ⟨70, -5⟩),
    some (.mk ⟨272, -4⟩ ⟨10, -4⟩ ⟨10, -4⟩), "psi(3770)".toList, [0]⟩,
  ⟨[100445], some (.mk ⟨39225, -4⟩ ⟨10, -4⟩ ⟨10, -4⟩),
    some (.mk ⟨352, -4⟩ ⟨22, -4⟩ ⟨22, -4⟩), "chi(c2)(3930)".toList, [0]⟩,
  ⟨[9000443], some (.mk ⟨4040, -3⟩ ⟨40, -4⟩ ⟨40, -4⟩),
    some (.mk ⟨85, -3⟩ ⟨12, -3⟩ ⟨12, -3⟩), "psi(4040)".toList, [0]⟩,
  ⟨[9010443], some (.mk ⟨4191, -3⟩ ⟨50, -4⟩ ⟨50, -4⟩),
    some (.mk ⟨69, -3⟩ ⟨10, -3⟩ ⟨10, -3⟩), "psi(4160)".toList, [0]⟩,
  ⟨[9020443], some (.mk ⟨4415, -3⟩ ⟨50, -4⟩ ⟨50, -4⟩),
    some (.mk ⟨110, -3⟩ ⟨13, -3⟩ ⟨13, -3⟩), "psi(4415)".toList, [0]⟩,
  ⟨[551], some (.mk ⟨93987, -4⟩ ⟨20, -4⟩ ⟨20, -4⟩),
    some (.mk ⟨10, -3⟩ ⟨50, -4⟩ ⟨40, -4⟩), "eta(b)(1S)".toList, [0]⟩,
  ⟨[553], some (.mk ⟨946040, -5⟩ ⟨10, -5⟩ ⟨10, -5⟩),
    some (.mk ⟨540, -7⟩ ⟨13, -7⟩ ⟨13, -7⟩), "Upsilon(1S)".toList, [0]⟩,
  ⟨[10551], some (.mk ⟨98594, -4⟩ ⟨50, -5⟩ ⟨50, -5⟩), none, "chi(b0)(1P)".toList, [0]⟩,
  ⟨[20553], some (.mk ⟨98928, -4⟩ ⟨40, -5⟩ ⟨40, -5⟩), none, "chi(b1)(1P)".toList, [0]⟩,
  ⟨[10553], some (.mk ⟨98993, -4⟩ ⟨80, -5⟩ ⟨80, -5⟩), none, "h(b)(1P)".toList, [0]⟩,
  ⟨[555], some (.mk ⟨99122, -4⟩ ⟨40, -5⟩ ⟨40, -5⟩), none, "chi(b2)(1P)".toList, [0]⟩,
  ⟨[100553], some (.mk ⟨100234, -4⟩ ⟨50, -5⟩ ⟨50, -5⟩),
    some (.mk ⟨320, -7⟩ ⟨26, -7⟩ ⟨26, -7⟩), "Upsilon(2S)".toList, [0]⟩,
  ⟨[20555], some (.mk ⟨101637, -4⟩ ⟨14, -4⟩ ⟨14, -4⟩), none, "Upsilon(2)(1D)".toList, [0]⟩,
  ⟨[110551], some (.mk ⟨102325, -4⟩ ⟨60, -5⟩ ⟨60, -5⟩), none, "chi(b0)(2P)".toList, [0]⟩,
  ⟨[120553], some (.mk ⟨102555, -4⟩ ⟨50, -5⟩ ⟨50, -5⟩), none, "chi(b1)(2P)".toList, [0]⟩,
  ⟨[110553], some (.mk ⟨102598, -4⟩ ⟨12, -4⟩ ⟨12, -4⟩), none, "h(b)(2P)".toList, [0]⟩,
  ⟨[100555], some (.mk ⟨102686, -4⟩ ⟨50, -5⟩ ⟨50, -5⟩), none, "chi(b2)(2P)".toList, [0]⟩,
  ⟨[200553], some (.mk ⟨103551, -4⟩ ⟨50, -5⟩ ⟨50, -5⟩),
    some (.mk ⟨203, -7⟩ ⟨19, -7⟩ ⟨19, -7⟩), "Upsilon(3S)".toList, [0]⟩,
  ⟨[220553], some (.mk ⟨105134, -4⟩ ⟨70, -5⟩ ⟨70, -5⟩), none, "chi(b1)(3P)".toList, [0]⟩,
  ⟨[200555], some (.mk ⟨105240, -4⟩ ⟨80, -5⟩ ⟨80, -5⟩), none, "chi(b2)(3P)".toList, [0]⟩,
  ⟨[300553], some (.mk ⟨105794, -4⟩ ⟨12, -4⟩ ⟨12, -4⟩),
    some (.mk ⟨205, -4⟩ ⟨25, -4⟩ ⟨25, -4⟩), "Upsilon(4S)".toList, [0]⟩,
  ⟨[9000553], some (.mk ⟨108852, -4⟩ ⟨26, -4⟩ ⟨16, -4⟩),
    some (.mk ⟨37, -3⟩ ⟨40, -4⟩ ⟨40, -4⟩), "Upsilon(10860)".toList, [0]⟩,
  ⟨[9010553], some (.mk ⟨11000, -3⟩ ⟨40, -4⟩ ⟨40, -4⟩),
    some (.mk ⟨24, -3⟩ ⟨80, -4⟩ ⟨60, -4⟩), "Upsilon(11020)".toList, [0]⟩]

/-- Parsing each data line for the charmonium and bottomonium states gives its row. -/
theorem map_parseLine_quarkoniumMassWidthLines :
    quarkoniumMassWidthLines.map (fun l => parseLine l.toList) =
      quarkoniumMassWidthRows.map some := by
  decide +kernel

end EpsilonEridani.Particles.PDG.Edition2026
