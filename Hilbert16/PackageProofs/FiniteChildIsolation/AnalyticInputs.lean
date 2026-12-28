import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-!
# Holomorphic inputs and exact normalization identities

The packet input is holomorphic on its actual path room. Root
representatives and first-band backgrounds inherit holomorphy from their
central representatives; the normalization uses the exact triangular sum.
Source: 03-separation.tex:114–120,270–294; 04-calculus.tex:90–109,141–158,315–354.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Every actual root representative inherits holomorphicity from its
covered central representative. Source: 04-calculus.tex:90–100,141–158. -/
theorem raw_root_analytic (A : PacketAtlas Tag F n b) (sign : Bool)
    (r : (A.raw sign (PacketLabel.root m)).Representative) :
    AnalyticOnNhd ℂ ((A.raw sign (PacketLabel.root m)).value r)
      ((A.raw sign (PacketLabel.root m)).domain r) := by
  intro x hx
  let s := (A.root_coverage sign r x hx).some
  apply (A.central_holomorphic s.representative x s.contains).congr
  filter_upwards [(A.central.domain_open s.representative).mem_nhds s.contains,
    ((A.raw sign (PacketLabel.root m)).domain_open r).mem_nhds hx] with y hy hraw
  exact (A.root_identity sign ((A.raw sign (PacketLabel.root m)).tag r) y
    ⟨r, hraw, rfl⟩ ⟨s.representative, hy, s.same_lift⟩).symm

/-- At index zero the zero prefix is the actual root label. -/
theorem zero_prefix_root (j : Fin m) (hj : j.val = 0) :
    (⟨j.castSucc, (0 : Space j.val)⟩ : PacketLabel m) = PacketLabel.root m := by
  rcases j with ⟨j, hjlt⟩
  dsimp only at hj
  subst j
  exact congrArg (fun α : Space 0 => (⟨0, α⟩ : PacketLabel m))
    (funext fun i => Fin.elim0 i)

/-- First-band background representatives are actual holomorphic roots;
later-band smooth backgrounds are not used in this conclusion.
Source: 04-calculus.tex:141–158,315–354. -/
theorem first_background_analytic (C : PacketCore Tag F n b) (sign : Bool) (i : Fin m)
    (r : (C.background sign C.firstBand i).Representative) :
    AnalyticOnNhd ℂ ((C.background sign C.firstBand i).value r)
      ((C.background sign C.firstBand i).domain r) := by
  have heq : C.background sign C.firstBand i =
      (C.backgroundAtlas i).raw sign (PacketLabel.root m) := by
    rw [C.background_raw_identity, zero_prefix_root C.firstBand C.firstBand_zero]
  revert r
  rw [heq]
  exact raw_root_analytic (C.backgroundAtlas i) sign

/-- A triangular coefficient row is exactly its strictly later part. -/
theorem triangular_sum (i : Fin m) (v : Fin m → ℂ) :
    (∑ l, (F.coefficient i l : ℂ) * v l) =
      ∑ l ∈ Finset.univ.filter (i < ·), (F.coefficient i l : ℂ) * v l := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l _ hl
  have hli : l ≤ i := le_of_not_gt (by simpa using hl)
  simp [F.triangular i l hli]

theorem formula_sum_eval (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simpa [PacketFormula.sum, PacketFormula.eval] using congrArg (f.eval v x + ·) ih

/-- The normalization formula has the exact current-scale exponential value.
Source: 04-calculus.tex:337–354. -/
theorem normalization_eval (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i, (ν i : ℂ) * Complex.exp (v (.logarithm sign j i) x)) := by
  simp [PacketFormula.normalization, PacketFormula.eval, formula_sum_eval,
    List.map_ofFn, List.sum_ofFn]


/-- The original broad band is open; no collar-width regularity is needed. -/
theorem bandRoom_domain_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) := by
    exact continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))


/-- The empty prefix at a first-band index is the root label. -/
theorem zero_band_raw_label {m : ℕ} {j : Fin m} (hj : j.val = 0) (ell : Space m) :
    (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m) = PacketLabel.root m := by
  rcases j with ⟨v, hv⟩
  dsimp only [Fin.val_mk] at hj
  subst v
  unfold PacketLabel.root
  apply Sigma.ext (by rfl)
  apply heq_of_eq
  funext i
  exact Fin.elim0 i

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The actual free and ordinary input functions are holomorphic on their
common path room. -/
theorem packetInput_analytic {z : ℂ}
    (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
    AnalyticAt ℂ T.input z := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases (fun a => ?_) (fun c => ?_) i
  · apply AnalyticAt.congr (analyticAt_pi_iff.mp (T.ordinary.holomorphic z hord) a)
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_left]
  · apply AnalyticAt.congr
      ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z hpath) c).cexp')
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_right]

end Hilbert16.PackageProofs.FiniteChildIsolation
