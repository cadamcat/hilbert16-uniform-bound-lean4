import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.PrimitiveRealization
/-! # The retained free path at a pair of trial points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m k M r : ℕ} {F : FlagSignature m k} {F' : FlagSignature M r}

/-- The retained smallest node is still the smallest node of the refined path. -/
def KeepsSmallest (free : Fin k ↪o Fin r) (old : FreePath F) (new : FreePath F') : Prop :=
  F'.freeNode (free (pathSmallestFree old)) = new.smallestNode

/-- Compare the retained logarithms on the original parameter domains and at
the chosen samples. Source: `02-flags.tex:288–298`, `04-calculus.tex:95–100`. -/
def SameClockPath (free : Fin k ↪o Fin r) (old : FreePath F) (new : FreePath F')
    (z y : ℂ) : Prop :=
  EqOn old.freeLog (fun u => new.freeLog u ∘ free) (old.domain ∩ new.domain) ∧
  old.freeLog z = new.freeLog y ∘ free

/-- Continue the change of parameter on a refined open domain containing
the sample and a real tail. Where its image is in the old path domain it
reads the retained free logarithms at the same independent coordinates.
Source: `02-flags.tex:288–298`, `04-calculus.tex:95–100,1107–1117`. -/
def ReparametrizedPath (free : Fin k ↪o Fin r) (old : FreePath F) (new : FreePath F')
    (z y : ℂ) : Prop :=
  ∃ (V : Set ℂ) (φ : ℂ → ℂ), IsOpen V ∧ V ⊆ new.domain ∧ AnalyticOnNhd ℂ φ V ∧
    (∀ᶠ u : ℝ in atTop, (u : ℂ) ∈ V ∧ (φ u).im = 0) ∧
    Tendsto (fun u : ℝ => (φ u).re) atTop atTop ∧
    EqOn (old.freeLog ∘ φ) (fun u => new.freeLog u ∘ free) (V ∩ φ ⁻¹' old.domain) ∧
    y ∈ V ∧ z ∈ old.domain ∧ φ y = z

/-- Read the old lifted logarithms at the fine path's retained inputs.
The smallest logarithm sets the real parameter on each path.
Source: `02-flags.tex:288–298`, `04-calculus.tex:95–100,1107–1117`. -/
def KeepsPath (free : Fin k ↪o Fin r) (old : FreePath F) (new : FreePath F')
    (z y : ℂ) : Prop :=
  (KeepsSmallest free old new ∧ SameClockPath free old new z y) ∨
    (¬ KeepsSmallest free old new ∧ ReparametrizedPath free old new z y)

theorem keepsPath_iff_sameClock {free : Fin k ↪o Fin r} {old : FreePath F} {new : FreePath F'}
    {z y : ℂ} (smallest : KeepsSmallest free old new) :
    KeepsPath free old new z y ↔ SameClockPath free old new z y := by
  simp [KeepsPath, smallest]

theorem keepsPath_iff_reparametrized
    {free : Fin k ↪o Fin r} {old : FreePath F} {new : FreePath F'}
    {z y : ℂ} (fresh : ¬ KeepsSmallest free old new) :
    KeepsPath free old new z y ↔ ReparametrizedPath free old new z y := by
  simp [KeepsPath, fresh]

/-- At a common parameter in both domains the original comparison
is the reparametrized comparison with the identity map. -/
theorem SameClockPath.identity {free : Fin k ↪o Fin r} {old : FreePath F} {new : FreePath F'}
    {y : ℂ} (h : SameClockPath free old new y y)
    (hy : y ∈ old.domain ∩ new.domain) :
    ReparametrizedPath free old new y y := by
  refine ⟨new.domain, id, new.domain_open, Subset.rfl, analyticOnNhd_id,
    ?_, ?_, ?_, hy.2, hy.1, rfl⟩
  · filter_upwards [eventually_gt_atTop new.start] with u hu
    exact ⟨new.ray u hu, Complex.ofReal_im _⟩
  · exact (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).congr'
      (Eventually.of_forall fun u => (Complex.ofReal_re u).symm)
  · exact fun u hu => h.1 ⟨hu.2, hu.1⟩

theorem SameClockPath.ray {free : Fin k ↪o Fin r} {old : FreePath F} {new : FreePath F'}
    {z y : ℂ} (h : SameClockPath free old new z y) (u : ℝ)
    (hu : max old.start new.start < u) (i : Fin k) :
    old.freeLog u i = new.freeLog u (free i) :=
  congrFun (h.1 (show (u : ℂ) ∈ old.domain ∩ new.domain from
    ⟨old.ray u (max_lt_iff.mp hu).1,new.ray u (max_lt_iff.mp hu).2⟩)) i

theorem KeepsPath.ray {free : Fin k ↪o Fin r} {old : FreePath F} {new : FreePath F'}
    {z y : ℂ} (h : KeepsPath free old new z y) (smallest : KeepsSmallest free old new) (u : ℝ)
    (hu : max old.start new.start < u) (i : Fin k) :
    old.freeLog u i = new.freeLog u (free i) :=
  ((keepsPath_iff_sameClock smallest).mp h).ray u hu i

/-- Both ways of matching a path identify its free logarithms at the actual
sample parameters. -/
theorem KeepsPath.sample {free : Fin k ↪o Fin r} {old : FreePath F} {new : FreePath F'}
    {z y : ℂ} (h : KeepsPath free old new z y) :
    old.freeLog z = new.freeLog y ∘ free := by
  rcases h with ⟨_, same⟩ | ⟨_, V, φ, _, _, _, _, _, eq, hy, hz, sample⟩
  · exact same.2
  · have image : φ y ∈ old.domain := sample.symm ▸ hz
    have atSample := eq (show y ∈ V ∩ φ ⁻¹' old.domain from ⟨hy, image⟩)
    simpa only [Function.comp_apply, sample] using atSample

theorem keepsPath_self (old : FreePath F) (z : ℂ) :
    KeepsPath (OrderIso.refl _).toOrderEmbedding old old z z :=
  Or.inl ⟨freeNode_pathSmallestFree old, fun _ _ => rfl, rfl⟩

#print axioms keepsPath_iff_sameClock
#print axioms SameClockPath.identity
#print axioms KeepsPath.ray
#print axioms KeepsPath.sample
#print axioms keepsPath_self

end Hilbert16.CleanRoom.Refinement
