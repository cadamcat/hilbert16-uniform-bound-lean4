import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
/-!
# Variations from their first controlled member on

The explicit paths and their controlled variations from a fixed member on are
again explicit paths and controlled variations, whose angular ranges are
controlled from the first member on.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

/-- The explicit paths from the member `d` on. -/
def shiftPaths (X : ExplicitFlagPaths A B) (d : ℕ) : ExplicitFlagPaths A B where
  subsequence q := X.subsequence (q + d)
  strictMono a b h := X.strictMono (Nat.add_lt_add_right h d)
  smallest := X.smallest
  smallest_last := X.smallest_last
  path q := X.path (q + d)
  backstep q := X.backstep _
  anchor_parameter q := X.anchor_parameter _
  anchors_diverge := X.anchors_diverge.comp (tendsto_add_atTop_nat d)
  through_anchor q := X.through_anchor _
  background_constant q := X.background_constant _
  dependent_uncapped q := X.dependent_uncapped _
  tuning q := X.tuning (q + d)
  tuning_zero l := (X.tuning_zero l).comp (tendsto_add_atTop_nat d)
  rules q := X.rules _

/-- Controlled variations from their first controlled member on. -/
def shiftVariations {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) :
    ControlledPathVariations (shiftPaths X V.first) J where
  path q := V.path (q + V.first)
  same_free q := V.same_free _
  same_anchor q := V.same_anchor _
  same_exceptional q := V.same_exceptional _
  backstep q := V.backstep _
  first := 0
  width := V.width
  width_large := V.width_large
  constant := V.constant
  constant_positive := V.constant_positive
  determination q := V.determination (q + V.first)
  background q := V.background (q + V.first)
  path_domain q _ := V.path_domain _ (Nat.le_add_left _ _)
  domain q _ := V.domain _ (Nat.le_add_left _ _)
  background_domain q _ := V.background_domain _ (Nat.le_add_left _ _)
  current_background q _ := V.current_background _ (Nat.le_add_left _ _)
  real_background q := V.real_background _
  background_bound q := V.background_bound _
  background_defect q _ := V.background_defect _ (Nat.le_add_left _ _)

instance firstZero_shiftVariations {X : ExplicitFlagPaths A B} {J : ℕ}
    (V : ControlledPathVariations X J) : FirstZero (shiftVariations V) := ⟨rfl⟩

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
