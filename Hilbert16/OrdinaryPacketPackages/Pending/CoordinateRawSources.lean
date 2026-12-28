import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
/-! # The coordinate raws have no defect sources -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A constant function of one complex variable has zero path defect. -/
private theorem const_pathDefect_zero (c : ℂ) (z : ℂ) :
    fderiv ℝ (fun _ : ℂ => c) z Complex.I -
      Complex.I * fderiv ℝ (fun _ : ℂ => c) z 1 = 0 := by
  simp [fderiv_const_apply]

/-- A genuinely holomorphic function of one complex variable has zero path defect.
Source: 04-calculus.tex:101–127. -/
private theorem analyticPathDefect_zero {f : ℂ → ℂ} {z : ℂ} (analytic : AnalyticAt ℂ f z) :
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = 0 := by
  have realDerivative := analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [realDerivative.fderiv]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  apply sub_eq_zero.mpr
  simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)

/-- Every independent jet of the zero function vanishes. -/
private theorem complexIndependentJet_const_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons _ rest ih =>
    funext x
    simp only [complexIndependentJet, ih, fderiv_const_apply, zero_apply]

/-- A constant ambient function has zero independent defect. -/
private theorem inputDefect_const {d : ℕ} (p : Fin d) (c : ℂ) (x : ComplexSpace d) :
    inputDefect p (fun _ : ComplexSpace d => c) x = 0 := by
  simp only [inputDefect, complexIndependentJet, fderiv_const_apply,
    zero_apply, mul_zero, sub_self]

/-- Every nonempty independent jet of a coordinate projection is constant.
Source: 04-calculus.tex:95–127. -/
private theorem coordinate_jet_const {d : ℕ} (i₀ : Fin d)
    (word : List (ComplexDerivativeSlot d)) (nonempty : word ≠ []) :
    ∃ v : ℂ, complexIndependentJet word (fun x : ComplexSpace d => x i₀) = fun _ => v := by
  induction word with
  | nil => exact (nonempty rfl).elim
  | cons slot rest ih =>
    cases rest with
    | nil =>
      let L := (ContinuousLinearMap.proj i₀ : ComplexSpace d →L[ℂ] ℂ).restrictScalars ℝ
      refine ⟨L (Pi.single slot.1 (if slot.2 then Complex.I else 1)), ?_⟩
      funext x
      change fderiv ℝ L x _ = _
      rw [L.fderiv]
    | cons next tail =>
      obtain ⟨v, hv⟩ := ih (by simp)
      refine ⟨0, ?_⟩
      funext x
      change fderiv ℝ (complexIndependentJet (next :: tail)
        (fun x : ComplexSpace d => x i₀)) x _ = 0
      rw [hv, fderiv_const_apply]
      rfl

/-- Every independent jet of a coordinate projection has zero anti-Cauchy–Riemann
defect: the projection is complex-linear, and every higher jet is constant.
Source: 04-calculus.tex:95–127. -/
private theorem projection_independent_defect_zero {d : ℕ} (i₀ : Fin d)
    (word : List (ComplexDerivativeSlot d)) (p : Fin d) (x : ComplexSpace d) :
    inputDefect p (complexIndependentJet word (fun y : ComplexSpace d => y i₀)) x = 0 := by
  classical
  by_cases empty : word = []
  · subst empty
    let L := (ContinuousLinearMap.proj i₀ : ComplexSpace d →L[ℂ] ℂ).restrictScalars ℝ
    change fderiv ℝ L x (Pi.single p Complex.I) -
      Complex.I * fderiv ℝ L x (Pi.single p 1) = 0
    rw [L.fderiv]
    change (Pi.single p Complex.I : ComplexSpace d) i₀ -
      Complex.I * (Pi.single p (1 : ℂ) : ComplexSpace d) i₀ = 0
    by_cases h : p = i₀
    · subst i₀
      simp
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  · obtain ⟨_, hv⟩ := coordinate_jet_const i₀ word empty
    unfold inputDefect
    rw [hv]
    simp [complexIndependentJet, fderiv_const_apply]

/-- The coordinate component of a packet input is holomorphic on each room:
the ordinary test is holomorphic on its domain, and the room lies in that domain.
Source: 04-calculus.tex:101–127,210–285. -/
private theorem ordinaryCoordinate_analytic {O : PacketRequest m n k b}
    (T : PacketTest F n b O) (j : Fin n) (sign : Bool) (i : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign i).domain) :
    AnalyticAt ℂ (fun w => T.input w (Fin.castAdd k j)) z := by
  have h := ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt
      (T.ordinary.value z)).comp
    (T.ordinary.holomorphic z (T.room_ordinary_range hz).1)
  simpa only [PacketTest.input, Fin.append_left, Function.comp_def,
    ContinuousLinearMap.proj_apply] using h

/-- Independent jets of a coordinate raw value have zero anti-Cauchy–Riemann
defect. A zero prefix is the coordinate projection; every other label is zero.
Source: 04-calculus.tex:95–127,210–285. -/
private theorem coordinateValue_independentDefect_zero (j : Fin n) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (p : Fin (n + k))
    (x : ComplexSpace (n + k)) :
    inputDefect p (complexIndependentJet word (coordinateValue k j α)) x = 0 := by
  classical
  by_cases hα : α.2 = 0
  · have hval : coordinateValue k j α = fun y => y (Fin.castAdd k j) := by
      funext y
      unfold coordinateValue
      rw [ite_eq_left hα]
    rw [hval]
    exact projection_independent_defect_zero (Fin.castAdd k j) word p x
  · have hval : coordinateValue k j α = fun _ => (0 : ℂ) := by
      funext y
      unfold coordinateValue
      rw [ite_eq_right hα]
    rw [hval, complexIndependentJet_const_zero]
    exact inputDefect_const p 0 x

/-- The path defect of a coordinate raw jet vanishes on a room. An empty jet of
a zero prefix is the ordinary coordinate, holomorphic on the room; every other
jet is constant.
Source: 04-calculus.tex:101–127,210–285. -/
private theorem coordinateValue_pathDefect_zero {O : PacketRequest m n k b}
    (T : PacketTest F n b O) (j : Fin n) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (sign : Bool) (i : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign i).domain) :
    fderiv ℝ (fun w => complexIndependentJet word (coordinateValue k j α) (T.input w)) z
        Complex.I -
      Complex.I *
        fderiv ℝ (fun w => complexIndependentJet word (coordinateValue k j α) (T.input w)) z 1 =
      0 := by
  classical
  by_cases hα : α.2 = 0
  · have hval : coordinateValue k j α = fun y => y (Fin.castAdd k j) := by
      funext y
      unfold coordinateValue
      rw [ite_eq_left hα]
    rw [hval]
    by_cases hw : word = []
    · subst hw
      simp only [complexIndependentJet]
      exact analyticPathDefect_zero (ordinaryCoordinate_analytic T j sign i hz)
    · obtain ⟨v, hv⟩ := coordinate_jet_const (Fin.castAdd k j) word hw
      have hcomp : (fun w => complexIndependentJet word
          (fun y : ComplexSpace (n + k) => y (Fin.castAdd k j)) (T.input w)) = fun _ => v := by
        funext w
        rw [hv]
      rw [hcomp]
      exact const_pathDefect_zero v z
  · have hval : coordinateValue k j α = fun _ => (0 : ℂ) := by
      funext y
      unfold coordinateValue
      rw [ite_eq_right hα]
    rw [hval, complexIndependentJet_const_zero]
    exact const_pathDefect_zero 0 z

/-- Jets of a coordinate raw on the overlay evaluation are the independent jets
of the coordinate value along the base input. -/
private theorem coordinateOverlay_raw_jet (P : RealPacketField Tag F n b) (j : Fin n)
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    (s : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((PacketAtom.raw s α).evaluation (coordinateOverlayEvaluation P j hPO E)).jet word z =
      complexIndependentJet word (coordinateValue k j α) (T.input z) := rfl

/-- Both defect directions of a coordinate raw vanish at every room point. -/
private theorem coordinateRaw_liftedDefect_zero (P : RealPacketField Tag F n b) (j : Fin n)
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    (s : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (sign : Bool) (i : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign i).domain) :
    liftedDefect ((PacketAtom.raw s α).evaluation (coordinateOverlayEvaluation P j hPO E))
      word direction z = 0 := by
  cases direction with
  | independent p =>
    simp only [liftedDefect]
    rw [coordinateOverlay_raw_jet P j hPO E s α ((p, true) :: word) z,
      coordinateOverlay_raw_jet P j hPO E s α ((p, false) :: word) z]
    exact coordinateValue_independentDefect_zero j α word p (T.input z)
  | path =>
    simp only [liftedDefect]
    have heq : ((PacketAtom.raw s α).evaluation
        (coordinateOverlayEvaluation P j hPO E)).jet word =
        fun w => complexIndependentJet word (coordinateValue k j α) (T.input w) := by
      funext w
      exact coordinateOverlay_raw_jet P j hPO E s α word w
    rw [heq]
    exact coordinateValue_pathDefect_zero T j α word sign i hz

/-- Every requested coordinate raw has the empty source decomposition: its
jets are complex-affine functions of the input, so both independent and path
defects vanish on the rooms (the ordinary test is holomorphic on its domain).
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,210–285. -/
theorem coordinateRaw_sourceDecomposition (P : RealPacketField Tag F n b) (j : Fin n)
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    (sign : Bool) (i : Fin m) (s : Bool) (α : PacketLabel m)
    (hreq : RequestedSourceObject (R.overlay O) sign i
      (PacketAtom.raw s α : PacketAtom (coordinateCore P j)))
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (H : RateThreshold m)
    (cover : ∀ z : ℂ, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z) :
    ∃ D : SourceDecomposition (coordinateOverlayEvaluation P j hPO E) sign i
        (PacketAtom.raw s α) word direction H, D.count = 0 := by
  have ref := PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)
  rcases hreq with ⟨β, eq, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq, _⟩ <;> cases eq
  refine ⟨⟨0, Fin.elim0, ?_, ?_, fun _ => rfl⟩, rfl⟩
  · intro z hz
    exact ((cover z hz.1.2).weaken ref).1 sign _ hz.2
  · intro z hz
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact coordinateRaw_liftedDefect_zero P j hPO E sign ⟨i.castSucc, β⟩ word
      direction sign i (T.weaken_domain_subset ref hz.1.1.1)

end Hilbert16.OrdinaryPacketPackages
