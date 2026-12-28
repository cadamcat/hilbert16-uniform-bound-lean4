import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
/-! # A supported source from an exponential defect estimate -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}

/-- At each requested point the defect is zero, so the supported sum
is empty. Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–127. -/
def zeroReadyDecomposition (a : PacketAtom C) (wd : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (hatom : T.sourceRegion H sign j a ⊆ a.domain E)
    (hzero : ∀ z ∈ (T.geometry.room sign j).domain, z ∈ a.domain E → H.Ready T.path z.re →
      liftedDefect (a.evaluation E) wd direction z = 0) :
    SourceDecomposition E sign j a wd direction H := by
  refine ⟨0, Fin.elim0, hatom, ?_, fun _ => rfl⟩
  intro z hz
  rw [hzero z hz.1.1.1 (hatom hz) hz.1.2.2, Finset.univ_eq_empty, Finset.sum_empty]

/-- Keep the defect on the admitted source region and extend the source
by zero. Its cost and precision are fixed before the loss level.
Source: 03-separation.tex:174–205, 04-calculus.tex:101–127, 08-mixed.tex:1185–1224. -/
def readyCutoffDecomposition (a : PacketAtom C) (wd : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (c : C.Cutoff) (r : Fin m) (hr : r < j) (hd : r ∉ Set.range F.freeNode)
    (hl : ∀ l, l < j → F.coefficient r l = 0)
    (cos : Option (Fin m)) (hc : ∀ l, cos = some l → j ≤ l)
    (cost : ℂ → ℝ) (P c₀ : ℝ) (hP : 0 < P) (hc₀ : 0 < c₀)
    (hatom : T.sourceRegion H sign j a ⊆ a.domain E)
    (hregion : (T.geometry.room sign j).domain ⊆
      (SourceMechanism.cutoff c r hr hd hl cos hc).region E sign)
    (hcost : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → 0 < cost z)
    (hbaseline : ∀ z ∈ (T.geometry.room sign j).domain,
      (SourceMechanism.cutoff c r hr hd hl cos hc).baseline sign T z = cost z)
    (hdef : ∀ z ∈ (T.geometry.room sign j).domain, z ∈ a.domain E → H.Ready T.path z.re →
      ‖liftedDefect (a.evaluation E) wd direction z‖ ≤ P * Real.exp (-(c₀ * cost z))) :
    SourceDecomposition E sign j a wd direction H := by
  classical
  let S := T.sourceRegion H sign j a
  let v := S.indicator (liftedDefect (a.evaluation E) wd direction)
  have bound (z : ℂ) : ‖v z‖ ≤ P * Real.exp (-(min c₀ 1 * cost z)) := by
    by_cases hz : z ∈ S
    · rw [show v z = _ from Set.indicator_of_mem hz (liftedDefect (a.evaluation E) wd direction)]
      have pos := hcost z hz.1.1.1 hz.1.2.2
      apply (hdef z hz.1.1.1 (hatom hz) hz.1.2.2).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le))) hP.le
    · rw [show v z = 0 from Set.indicator_of_notMem hz (liftedDefect (a.evaluation E) wd direction), norm_zero]
      exact mul_nonneg hP.le (Real.exp_pos _).le
  let src : PacketSource E sign j H := {
    mechanism := .cutoff c r hr hd hl cos hc
    value := v
    support := by
      intro z nz
      have inside : z ∈ S := by
        by_contra outside
        exact nz (Set.indicator_of_notMem outside (liftedDefect (a.evaluation E) wd direction))
      exact hregion inside.1.1.1
    cost := cost
    costLower := 1
    costLower_positive := one_pos
    cost_comparison := fun z hz _ _ => by rw [one_mul, hbaseline z hz]
    cost_positive := fun z hz ready _ => hcost z hz ready
    prefactor := P
    prefactor_positive := hP
    precision := min c₀ 1
    precision_positive := lt_min hc₀ one_pos
    estimate := fun z _ _ => by simpa only [neg_mul] using bound z }
  refine ⟨1, fun _ => src, hatom, ?_, ?_⟩
  · intro z hz
    rw [Fin.sum_univ_one]
    exact (Set.indicator_of_mem (show z ∈ S from hz)
      (liftedDefect (a.evaluation E) wd direction)).symm
  · intro hj
    have := Fin.lt_def.mp hr
    omega

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
