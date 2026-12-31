/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Particles.ParticleConfiguration
public import EpsilonEridani.Particles.Parton.Species

/-!
# Parton configurations

A parton configuration labels each four-momentum by a parton species and a colour.
-/

public section

namespace EpsilonEridani.Particles

/-- Parton configurations with quark flavours in `Flavor` and colour labels in `Color`. -/
abbrev PartonConfiguration (Flavor : Type) (Color : Type*) :=
  ParticleConfiguration 3 (Parton.Species Flavor × Color)

end EpsilonEridani.Particles
