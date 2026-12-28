import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimates.Construction.RealBoundaryChain
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.RealTower
import Hilbert16.PackageProofs.PathEstimates.Construction.Rules
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}

theorem descendant_gt {n i : Fin m} (hin : i < n) {ℓ : ℕ}
    (hlinks : ∀ s, s < ℓ → LeadingChild F (descendant (F := F) n s) (descendant (F := F) n (s + 1))) :
    ∀ s, s ≤ ℓ → i < descendant (F := F) n s := by
  intro s
  induction s with
  | zero => intro _; exact hin
  | succ s ih => intro hs; exact (ih (by omega)).trans (hlinks s (by omega)).2.1

/-- The tower level `exp^[r] (2 f_t)` of the `q`-th path. -/
def towerLevel (V : ControlledPathVariations X J) (q : ℕ) (t : Fin k) (r : ℕ) : ℝ → ℝ :=
  levelFun r (fun s => 2 * pathLog V q (F.freeNode t) s)

theorem towerLevel_smooth (q : ℕ) (t : Fin k) (r : ℕ) : Smooth (towerLevel V q t r) :=
  levelFun_smooth ((pathLog_smooth V q _).const_mul 2) r

theorem deriv_sub_smooth {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) {u : ℝ} :
    deriv (fun t => f t - g t) u = deriv f u - deriv g u :=
  ((((hf 1).differentiable (by norm_num) u).hasDerivAt).sub
    (((hg 1).differentiable (by norm_num) u).hasDerivAt)).deriv

theorem deriv_sq_smooth {g : ℝ → ℝ} (hg : Smooth g) (u : ℝ) :
    deriv (fun s => g s ^ 2) u = 2 * g u * deriv g u := by
  have hd : HasDerivAt g (deriv g u) u := (((hg 1).differentiable (by norm_num)) u).hasDerivAt
  have h2 : HasDerivAt (fun s => g s * g s) (deriv g u * g u + g u * deriv g u) u := hd.mul hd
  have e : (fun s => g s ^ 2) = fun s => g s * g s := funext fun s => sq _
  rw [e, h2.deriv]; ring

end Hilbert16.PackageProofs.PathEstimates
