import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedTangent
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.UniformOpeningWidth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.WidthDerivative
/-! # The width at the matched ordinary thickness center

On every actual ordinary continuation, the opening equation
bounds the transverse coordinate by a fixed multiple of the
current width power. All other coordinates are read from the
ordinary comparison with the lower member. The exact free inputs
and the vanishing first derivative of the positive width power
preserve its size at the lower center. Source:
`05-elimination.tex:120–135,439–493,891–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E Z : Endpoint source} {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {h : I.Earlier E} {time : ℕ → ℕ} {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}

/-- Transport the measured lower input to the ambient zero section. -/
def ordinarySectionInput (p : CommonInputs D E R.mode.fresh) (x : Space (E.n+E.k)) :=
  I.inputAt J R.augmented.2.2.2.1 (C.atStart (p.project x))

/-- The lower reading has exactly the free inputs of the ambient
physical input. -/
theorem ordinarySectionInput_free (h : I.Earlier E) (p : CommonInputs D E R.mode.fresh)
    (x : Space (E.n+E.k)) (j : Fin I.k) :
    R.ordinarySectionInput p x (Fin.natAdd I.n j) = I.inputAt E h x (Fin.natAdd I.n j) := by
  obtain ⟨hk,_⟩ := Endpoint.inputAt_free h
  simp only [ordinarySectionInput,R.augmented.2.2.2.1.read_free R.augmented.2.1,Segment.atStart,
    C.earlier.read_free C.sameFree,CommonInputs.project,Fin.append_right,h.read_free hk,Fin.cast_cast]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The current and lower-center width powers are comparable on
the actual ordinary continuations of the same calculation. -/
theorem ordinarySectionInput_width (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (lower : ∀ j, (proj.ordinary j).val = j.val)
    (inputs : R.ordinaryInputs h C.earlier p proj 1) (tail : E.Earlier Z) (fixed : tail.fixedFree) :
    ∀ᶠ a in atTop,
      let x := E.inputAt Z tail (Z.anchors.point a)
      let ρ := R.currentPower (h.trans tail) a
      0 < ρ ∧ ρ / 2 ≤ R.widthPower (R.ordinarySectionInput p x) ∧ R.widthPower (R.ordinarySectionInput p x) ≤ 2*ρ := by
  let x := fun a => I.inputAt Z (h.trans tail) (Z.anchors.point a)
  let t (a : ℕ) := E.inputAt Z tail (Z.anchors.point a)
  let u := fun a => C.atStart (p.project (t a))
  let y := fun a => R.ordinarySectionInput p (t a)
  let ρ := R.currentPower (h.trans tail)
  obtain ⟨K,hK,all⟩ := equation.current_uniform calculus
  obtain ⟨lim,pos,transverse⟩ := all Z tail
  have Kpos : 0 < K := zero_lt_one.trans_le hK
  have distBound : ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * ρ a := by
    filter_upwards [inputs Z tail fixed,pos,transverse] with a ha hp ht
    apply (dist_pi_le_iff (mul_nonneg Kpos.le hp.le)).mpr
    intro j
    rcases R.augmented.cases_index j with rfl | ⟨i,rfl⟩
    · obtain ⟨_,_,_,_,zero⟩ := Endpoint.restrict_inputAt R.augmented.2.2.2.1 R.augmented.2.2.2.2
      have hy : y a R.augmented.transverseIndex = 0 := zero _ _ rfl
      rw [Real.dist_eq,hy,zero_sub,abs_neg]
      exact ht
    · change dist (y a (R.ambientSlot i)) (x a (R.ambientSlot i)) ≤ K*ρ a
      have hy : y a (R.ambientSlot i) = u a i := by
        obtain ⟨_,_,_,read,_⟩ := Endpoint.restrict_inputAt R.augmented.2.2.2.1 R.augmented.2.2.2.2
        apply read
        induction i using Fin.addCases with
        | left i => rw [ambientSlot,Fin.addCases_left]; exact Or.inl ⟨i.isLt,rfl⟩
        | right i =>
          have dim := R.augmented.1
          right
          simp only [ambientSlot,Fin.addCases_right,Fin.val_natAdd,Fin.val_cast]
          omega
      rw [hy,← R.project_ambientSlot lower (x a) i,dist_comm]
      have err := dist_le_pi_dist (proj.project (x a)) (u a) i
      change dist (proj.project (x a)) (u a) ≤ ρ a ^ 1 at ha
      rw [pow_one] at ha
      exact (err.trans ha).trans (le_mul_of_one_le_left hp.le hK)
  have free : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a := by
    refine Eventually.of_forall fun a j => ?_
    change R.ordinarySectionInput p (t a) (Fin.natAdd I.n j) = x a (Fin.natAdd I.n j)
    rw [R.ordinarySectionInput_free h p,show x a = I.inputAt E h (t a) from congrFun (Endpoint.inputAt_trans h tail) (Z.anchors.point a)]
  have near : Tendsto (fun a => y a - x a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using lim.const_mul K)
    exact distBound.mono fun a ha => by rwa [dist_eq_norm] at ha
  have derivative := R.regular.derivative_segment calculus R.power_pos (h.trans tail).tracks_anchors
    (Eventually.of_forall fun a => (h.trans tail).inside _ (Z.anchors.admissible a)) free near (show 0 < 1 / (2*K) by positivity)
  filter_upwards [derivative,distBound,pos] with a hb hd hp
  have err : dist (R.widthPower (y a)) (ρ a) ≤ (1/(2*K))*(K*ρ a) :=
    hb.2.2.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have cancel : 1/(2*K)*(K*ρ a) = ρ a/2 := by field_simp
  rw [cancel,Real.dist_eq] at err
  exact ⟨hp,by linarith [(abs_le.mp err).1],by linarith [(abs_le.mp err).2]⟩

#print axioms ordinarySectionInput_free
#print axioms ordinarySectionInput_width

end Hilbert16.CleanRoom.LiftRequest
