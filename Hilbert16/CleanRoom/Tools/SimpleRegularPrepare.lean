import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.ThicknessSample
import Hilbert16.CleanRoom.Tools.RestrictionEquation
import Hilbert16.CleanRoom.Tools.RestrictionPrepare
import Hilbert16.CleanRoom.Tools.RestrictionRegular
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact anchor values for the independent regular coordinate

Insert the actual operand value as the passive variable before solving
its regular equation. The resulting equation vanishes at every sampled
input, including samples where the operand is zero.
Source: `05-elimination.tex:710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open scoped Topology

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K}
  {c : Space l} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + 1) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem prepare_regular_at_values (H : StageHistory source Y B)
    (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (d + 1) (l + 1) M K)
    (adm : Stage.wellFormed Y B f) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive) (can : Stage.canStore Y B f ok)
    (g : Space (l + 1) → ℝ) (an : AnalyticAt ℝ g (Fin.append c u))
    (coeff : ∀ sign, (((H.packet f).get ok).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (zero : g (Fin.append c u) = 0)
    (regular : fderiv ℝ (fun x : Space 1 => g (Fin.append c x)) u (fun _ => 1) ≠ 0)
    (lim : Tendsto (H.value f ∘ B.point) atTop (𝓝 0)) :
    ∃ (Y' : Fin (d + 2 + 1) → RealPacketField Tag G (l + 1 + 1)
        (Fin.append (Fin.append c (0 : Space 1)) u))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (h : H.endpoint.Earlier H'.endpoint),
      H'.endpoint.instructions = H.endpoint.instructions ++
        [.absorb f, .passive (0 : Space 1),
          .affine (Fin.append (Fin.append c u) (0 : Space 1))
            (Fin.append (Fin.append c (0 : Space 1)) u) (Replacement.swap l),
          .absorb (Replacement.regularEquation (d+1) l M K)] ∧
      H.endpoint.AnchorsKept H'.endpoint h ∧
      Stage.Regular Y' (fun _ : Fin 1 => Fin.last (d+2)) ∧
      (∀ a, (Y' (Fin.last (d+2))).value (B'.point a) = 0) ∧
      (∀ x ∈ H'.endpoint.field.core.realDomain,
        (Y' (Fin.last (d+2))).value x = x (Fin.castAdd K (Replacement.fresh l)) -
          H.value f (H.endpoint.inputAt H'.endpoint h x)) ∧
      ∀ a, B'.point a (Fin.castAdd K (Replacement.fresh l)) =
        H.value f (B.point (H.endpoint.indexAt H'.endpoint h a)) := by
  let H₁ := H.absorb f adm ok pos can
  let h₁ := (H.storeSegment f adm ok pos can).earlier
  have coeff₁ (sign : Bool) : ((H₁.endpoint.slots (Fin.last (d+1))).core.tree.array sign).coeff 0 =
      realCoefficientGerm g an := by
    change ((Stage.store Y B f ok can (Fin.last (d+1))).core.tree.array sign).coeff 0 = _
    simp only [Stage.store, Stage.cut, Stage.stored, Fin.snoc_last]
    exact coeff sign
  let values (a : ℕ) : Space 1 := fun _ => (H₁.endpoint.slots (Fin.last (d+1))).value (H₁.endpoint.anchors.point a)
  have exact₁ (a : ℕ) : values a 0 = H.value f (B.point (H.endpoint.indexAt H₁.endpoint h₁ a)) := by
    calc values a 0 = H.value f (H₁.endpoint.anchors.point a) :=
      H.store_last_value f adm ok pos can _ (H₁.endpoint.anchors.admissible a)
    _ = H.value f _ := congrArg (H.value f) (H.absorb_anchors f adm ok pos can a)
    _ = _ := by rw [H.absorb_indexAt f adm ok pos can h₁]
  have hv : Tendsto values atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (lim.comp (Endpoint.indexAt_strictMono h₁).tendsto_atTop).congr fun a => (exact₁ a).symm
  let M₁ := Move.passive (Fin.append c u) (0 : Space 1) values hv
  obtain ⟨ok₁, points₁⟩ := H₁.passive_step (calculus.1 H₁.endpoint).2.1 (0 : Space 1)
    values hv
  let H₂ := H₁.move M₁ ok₁ points₁
  let h₂ := H₁.move_earlier M₁ ok₁ points₁
  let oldBase := Fin.append (Fin.append c u) (0 : Space 1)
  let newBase := Fin.append (Fin.append c (0 : Space 1)) u
  let M₂ := Move.affine oldBase newBase (Replacement.swap l)
  obtain ⟨ok₂, points₂⟩ := H₂.affine_step (calculus.1 H₂.endpoint).2.1 newBase (Replacement.swap l)
  let H₃ := H₂.move M₂ ok₂ points₂
  let h₃ := H₂.move_earlier M₂ ok₂ points₂
  let g₂ := g ∘ M₁.ordinary
  have an₂ : AnalyticAt ℝ g₂ oldBase := by
    apply an.comp_of_eq ((passiveOrdinaryProjection (𝕜 := ℝ) (l+1) 1).analyticAt _) ?_
    funext j
    simp [oldBase, passiveOrdinaryProjection, coordinateSelector_apply]
  have coeff₂ (sign : Bool) : ((H₂.endpoint.slots (Fin.last (d+1))).core.tree.array sign).coeff 0 =
      realCoefficientGerm g₂ an₂ :=
    Move.slots_real_coefficient M₁ H₁.endpoint.slots ok₁ (Fin.last (d+1)) rfl sign (coeff₁ sign)
  let g₃ := g₂ ∘ M₂.ordinary
  have an₃ : AnalyticAt ℝ g₃ newBase :=
    an₂.comp_of_eq (affineOrdinaryMap_analytic oldBase newBase (Replacement.swap l) newBase)
      (affineOrdinaryMap_base _ _ _)
  have coeff₃ (sign : Bool) : ((H₃.endpoint.slots (Fin.last (d+1))).core.tree.array sign).coeff 0 =
      realCoefficientGerm g₃ an₃ :=
    Move.slots_real_coefficient M₂ H₂.endpoint.slots ok₂ (Fin.last (d+1)) rfl sign (coeff₂ sign)
  have inv₁ (a : ℕ) : M₁.input K (M₁.sample K H₁.endpoint.anchors.point a) =
      H₁.endpoint.anchors.point a :=
    Move.input_sample_passive _ _ _ _ _ _
  have inv₂ (a : ℕ) : M₂.input K (M₂.sample K H₂.endpoint.anchors.point a) =
      H₂.endpoint.anchors.point a :=
    Move.input_sample_affine _ _ _ _ _
  have read₂ (a : ℕ) : (H₂.endpoint.slots (Fin.last (d+1))).value (H₂.endpoint.anchors.point a) = values a 0 := by
    have mem := (H₂.slot_domain (Fin.last (d+1))).symm.subset (H₂.endpoint.anchors.admissible a)
    have read := (M₁.actual H₁.endpoint.slots ok₁ (Fin.last (d+1)) mem).2
    have pt := congrFun (H₁.move_anchors M₁ ok₁ points₁) a
    have old := (congrArg (M₁.input K) pt).trans (inv₁ a)
    exact read.trans (congrArg (H₁.endpoint.slots (Fin.last (d+1))).value old)
  have read₃ (a : ℕ) : (H₃.endpoint.slots (Fin.last (d+1))).value (H₃.endpoint.anchors.point a) = values a 0 := by
    have mem := (H₃.slot_domain (Fin.last (d+1))).symm.subset (H₃.endpoint.anchors.admissible a)
    have read := (M₂.actual H₂.endpoint.slots ok₂ (Fin.last (d+1)) mem).2
    have pt := congrFun (H₂.move_anchors M₂ ok₂ points₂) a
    have old := (congrArg (M₂.input K) pt).trans (inv₂ a)
    exact read.trans ((congrArg (H₂.endpoint.slots (Fin.last (d+1))).value old).trans (read₂ a))
  have fresh (a : ℕ) : H₃.endpoint.anchors.point a (Fin.castAdd K (Replacement.fresh l)) = values a 0 := by
    have pt := (congrFun (H₂.move_anchors M₂ ok₂ points₂) a).trans
      (congrArg (fun x => M₂.sample K x a) (H₁.move_anchors M₁ ok₁ points₁))
    calc H₃.endpoint.anchors.point a (Fin.castAdd K (Replacement.fresh l)) =
        M₂.sample K (M₁.sample K H₁.endpoint.anchors.point) a (Fin.castAdd K (Replacement.fresh l)) :=
      congrArg (fun x => x (Fin.castAdd K (Replacement.fresh l))) pt
    _ = values a 0 := by
      change affinePacketInput K newBase oldBase (Replacement.swap l).symm
        (passiveInputInsert (l+1) 1 K (H₁.endpoint.anchors.point a) (values a))
          (Fin.castAdd K (Replacement.fresh l)) = values a 0
      rw [affinePacketInput_ordinary, affineOrdinaryMap, Pi.add_apply, Pi.sub_apply,
        Replacement.swap_symm_apply, Replacement.swap_symm_apply]
      rw [show (Replacement.fresh l : Fin (l+2)) = (Fin.last l).castSucc from rfl, Equiv.swap_apply_right]
      have first : ((Fin.last l).castSucc : Fin (l+1+1)) =
        Fin.castAdd 1 (Fin.natAdd l (0 : Fin 1)) := rfl
      have second : (Fin.last (l+1) : Fin (l+1+1)) = Fin.natAdd (l+1) (0 : Fin 1) := rfl
      simp [newBase, oldBase, passiveInputInsert, first, second]
  let e := Replacement.regularEquation (d+1) l M K
  have ade : Stage.wellFormed H₃.endpoint.slots H₃.endpoint.anchors e :=
    ⟨trivial,trivial,trivial⟩
  obtain ⟨good, _, pay⟩ := (calculus.1 H₃.endpoint).1 e ade
  have positive := Replacement.regularEquation_positive H₃.endpoint.slots H₃.endpoint.anchors
    (H₃.positive (Fin.last (d+1))) (Option.some_get good).symm
  let store := (pay positive).1
  let H₄ := H₃.absorb e ade good positive store
  let h₄ := (H₃.storeSegment e ade good positive store).earlier
  let g₄ := fun t => t (Replacement.fresh l) - g₃ t
  have an₄ : AnalyticAt ℝ g₄ newBase :=
    ((ContinuousLinearMap.proj (Replacement.fresh l) : Space (l+2) →L[ℝ] ℝ).analyticAt _).sub an₃
  have coeff₄ (sign : Bool) : ((H₄.endpoint.slots (Fin.last (d+2))).core.tree.array sign).coeff 0 =
      realCoefficientGerm g₄ an₄ := by
    change ((Stage.store _ _ e good store (Fin.last (d+2))).core.tree.array sign).coeff 0 = _
    simp only [Stage.store, Stage.cut, Stage.stored, Fin.snoc_last]
    change (((H₃.packet e).get good).core.tree.array sign).coeff 0 = _
    exact Replacement.regularEquation_coefficient H₃.endpoint.slots H₃.endpoint.anchors
      (H₃.positive (Fin.last (d+1))) an₃ coeff₃ (Option.some_get good).symm sign
  have eq (x : Space 1) : g₄ (Fin.append (Fin.append c (0 : Space 1)) x) = -g (Fin.append c x) := by
    change (Fin.append (m := l+1) (n := 1) (Fin.append c (0 : Space 1)) x : Space (l+2)) (Replacement.fresh l) -
      g (passiveOrdinaryProjection (l+1) 1 (affineOrdinaryMap oldBase newBase (Replacement.swap l)
        (Fin.append (Fin.append c (0 : Space 1)) x))) = _
    rw [Replacement.regular_swap_project]
    rw [show (Replacement.fresh l : Fin (l+2)) =
      Fin.castAdd 1 (Fin.natAdd l (0 : Fin 1)) from rfl, Fin.append_left, Fin.append_right]
    simp
  have reg : Stage.Regular H₄.endpoint.slots (fun _ : Fin 1 => Fin.last (d+2)) := by
    apply Stage.regular_scalar _ _ g₄ an₄ coeff₄
    · change g₄ (Fin.append (Fin.append c (0 : Space 1)) u) = 0
      rw [eq, zero, neg_zero]
    · rw [show (fun x : Space 1 => g₄ (Fin.append (Fin.append c (0 : Space 1)) x)) =
        -(fun x => g (Fin.append c x)) from funext eq, fderiv_neg, ContinuousLinearMap.neg_apply]
      exact neg_ne_zero.mpr regular
  refine ⟨_,_,H₄,((h₁.trans h₂).trans h₃).trans h₄, ?_, ?_, reg, ?_, ?_, ?_⟩
  · erw [H₃.absorb_instructions, H₂.move_instructions, H₁.move_instructions, H.absorb_instructions]
    simp [M₁,M₂,oldBase,newBase,e,List.append_assoc,Move.instruction]
  · exact (((H.absorb_anchorsKept f adm ok pos can h₁).trans
      (H₁.move_anchorsKept M₁ ok₁ points₁ inv₁ h₂)).trans
      (H₂.move_anchorsKept M₂ ok₂ points₂ inv₂ h₃)).trans
      (H₃.absorb_anchorsKept e ade good positive store h₄)
  · intro a
    erw [H₃.store_last_value e ade good positive store _ (H₄.endpoint.anchors.admissible a),
      H₃.absorb_anchors e ade good positive store]
    change H₃.endpoint.anchors.point _ (Fin.castAdd K (Replacement.fresh l)) +
      (-1) * (H₃.endpoint.slots (Fin.last (d+1))).value (H₃.endpoint.anchors.point _) = 0
    rw [fresh, read₃]
    ring
  · intro x hx
    let prior := ((h₁.trans h₂).trans h₃).trans h₄
    have atStep : H₄.endpoint.instructions[H.endpoint.instructions.length]? = some (.absorb f) := by
      erw [H₃.absorb_instructions, H₂.move_instructions, H₁.move_instructions, H.absorb_instructions]
      simp [List.append_assoc]
    have stored := prior.stored f atStep (Fin.last (d+1)).castSucc rfl x hx
    have old := h₄.slot (Fin.last (d+1)) (Fin.last (d+1)).castSucc rfl x hx
    rw [H₃.absorb_inputAt e ade good positive store h₄, id_eq] at old
    rw [H₃.store_last_value e ade good positive store x hx]
    change x (Fin.castAdd K (Replacement.fresh l)) +
      (-1) * (H₃.endpoint.slots (Fin.last (d+1))).value x = _
    rw [← old, stored, neg_one_mul, sub_eq_add_neg]
    rfl
  · intro a
    erw [H₃.absorb_anchors e ade good positive store]
    erw [fresh, exact₁]
    rw [Endpoint.indexAt_trans ((h₁.trans h₂).trans h₃) h₄,
      Endpoint.indexAt_trans (h₁.trans h₂) h₃, Endpoint.indexAt_trans h₁ h₂,
      H₁.move_indexAt M₁ ok₁ points₁ h₂, H₂.move_indexAt M₂ ok₂ points₂ h₃,
      H₃.absorb_indexAt e ade good positive store h₄]
    rfl

#print axioms prepare_regular_at_values

end Hilbert16.CleanRoom.StageHistory
