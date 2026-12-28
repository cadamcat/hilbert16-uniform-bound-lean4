import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticGrowth
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The raws of an analytic function of the ordinary coordinates have no defect sources

The raw functions are holomorphic on the cut, so all their independent jets are holomorphic there
(`OrdinaryAnalytic.jet_analytic`): their independent defects vanish, and along the input of a test, which is
holomorphic on the rooms, their path defects vanish. So every requested raw has the empty source decomposition
(`OrdinaryAnalytic.Datum.rawSourceDecomposition`).
Source: `03-separation.tex:174–205`; `04-calculus.tex:95–127,210–285`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A holomorphic function of one complex variable has zero path defect. -/
theorem analyticPathDefect_zero' {f : ℂ → ℂ} {z : ℂ} (analytic : AnalyticAt ℂ f z) :
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = 0 := by
  have realDerivative := analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [realDerivative.fderiv]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  apply sub_eq_zero.mpr
  simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)

/-- The independent jets of a function holomorphic on an open set are holomorphic there. -/
theorem jet_analytic {d : ℕ} {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    intro x hx
    let v : ComplexSpace d := Pi.single j (if im then Complex.I else 1)
    have eq : (fun y => fderiv ℂ (complexIndependentJet rest f) y v) =ᶠ[𝓝 x]
        complexIndependentJet ((j, im) :: rest) f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      change _ = fderiv ℝ (complexIndependentJet rest f) y v
      rw [((ih y hy).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      rfl
    have an : AnalyticAt ℂ (fun y => fderiv ℂ (complexIndependentJet rest f) y v) x :=
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih.fderiv x hx)
    exact an.congr eq

/-- A function holomorphic at a point has zero independent defect there. -/
theorem inputDefect_zero_of_analytic {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hf : AnalyticAt ℂ f x) (p : Fin d) : inputDefect p f x = 0 := by
  have hd := hf.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have single : (Pi.single p Complex.I : ComplexSpace d) = Complex.I • Pi.single p 1 := by
    funext q
    by_cases h : q = p
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  change fderiv ℝ f x (Pi.single p Complex.I) - Complex.I * fderiv ℝ f x (Pi.single p 1) = 0
  rw [hd.fderiv]
  change (fderiv ℂ f x) (Pi.single p Complex.I) - Complex.I * (fderiv ℂ f x) (Pi.single p 1) = 0
  rw [single, (fderiv ℂ f x).map_smul, smul_eq_mul, sub_self]

namespace Datum

variable (L : Datum n b)

theorem leafValue_analytic (α : PacketLabel m) : AnalyticOnNhd ℂ (L.leafValue k α) (L.cut k) := by
  by_cases hα : α.2 = 0
  · have same : L.leafValue k α = L.ordinaryValue k := by
      funext x
      simp only [leafValue, ordinaryValue, hα, ↓reduceIte]
    rw [same]
    exact L.ordinaryValue_analytic k
  · have same : L.leafValue k α = fun _ => 0 := by
      funext x
      simp only [leafValue, hα, ↓reduceIte]
    rw [same]
    exact analyticOnNhd_const

variable (K : PacketCore Tag F n b) (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain)

/-- Both defect directions of a raw of the function vanish at every room point. -/
theorem raw_liftedDefect_zero {R O : PacketRequest m n k b} (hPO : (L.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation K T) (s : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) (sign : Bool) (i : Fin m)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign i).domain) :
    liftedDefect ((PacketAtom.raw s α).evaluation (L.overlayEvaluate K inside R O hPO T E)) word direction z = 0 := by
  have cut : T.input z ∈ L.cut k := L.input_mem_cut (L.prepare_larger_of_refines hPO) T (mem_rooms hz)
  have jets := jet_analytic (L.cut_open k) (L.leafValue_analytic (k := k) α)
  cases direction with
  | independent p =>
    change inputDefect p (complexIndependentJet word (L.leafValue k α)) (T.input z) = 0
    exact inputDefect_zero_of_analytic (jets word _ cut) p
  | path =>
    change fderiv ℝ (fun w => complexIndependentJet word (L.leafValue k α) (T.input w)) z Complex.I -
      Complex.I * fderiv ℝ (fun w => complexIndependentJet word (L.leafValue k α) (T.input w)) z 1 = 0
    have input : AnalyticAt ℂ T.input z :=
      Hilbert16.PacketCalculus.PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
        (T.geometry.path_domain sign i hz)
    exact analyticPathDefect_zero' ((jets word _ cut).comp input)

/-- Every requested raw of the function has the empty source decomposition.
Source: `03-separation.tex:174–205`; `04-calculus.tex:101–127,210–285`. -/
theorem rawSourceDecomposition {R O : PacketRequest m n k b} (hPO : (L.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation K T) (sign : Bool) (i : Fin m) (s : Bool) (α : PacketLabel m)
    (hreq : RequestedSourceObject (R.overlay O) sign i (PacketAtom.raw s α : PacketAtom (L.core K inside)))
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (cover : ∀ z : ℂ, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z) :
    ∃ D : SourceDecomposition (L.overlayEvaluate K inside R O hPO T E) sign i (PacketAtom.raw s α) word direction H,
      D.count = 0 := by
  have ref := PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)
  rcases hreq with ⟨β, eq, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq, _⟩ <;> cases eq
  refine ⟨⟨0, Fin.elim0, ?_, ?_, fun _ => rfl⟩, rfl⟩
  · intro z hz
    exact (L.evaluation_coverAt K inside ref (L.prepare_larger_of_refines hPO) E (cover z hz.1.2)).1 sign _ hz.2
  · intro z hz
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact L.raw_liftedDefect_zero K inside hPO E sign ⟨i.castSucc, β⟩ word direction sign i
      (T.weaken_domain_subset ref hz.1.1.1)

end Datum

#print axioms jet_analytic
#print axioms Datum.raw_liftedDefect_zero
#print axioms Datum.rawSourceDecomposition

end Hilbert16.CleanRoom.OrdinaryAnalytic
