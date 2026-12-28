import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Tools.BoundedOrdinaryCoefficients
import Hilbert16.CleanRoom.Tools.OrdinaryBoundPullback
import Hilbert16.CleanRoom.Tools.OrdinaryWidthIdentity
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The uniform coefficient bounds of a completed ordinary center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y D : Endpoint source}

/-- The bound on a positive normalized center sum controls every
lower coefficient on every admitted tracked ordinary sequence,
with a constant chosen before the sequence. -/
theorem ordinary_coefficient_read
    (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (D.d+1)) (nz : ¬ (D.slots i).core.tree.array.IsZero)
    (p l : ℕ) (hl : 0 < l) (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l)
    (z : Fin Y.n) (input : Space (D.n+D.k) → Space (Y.n+Y.k))
    (read : ∀ x ∈ D.field.core.realDomain, (D.slots i).value x =
      Y.history.value ((PacketFormula.base (Fin.last Y.d) : Y.Expression).centerSum z p l (p-1)) (input x)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℕ → Space (D.n+D.k)) (s : ℕ → ℕ),
      Tracks D.anchors.point D.b x s → (∀ᶠ a in atTop, x a ∈ D.field.core.realDomain) →
      ∀ᶠ a in atTop, ∀ q < p-1,
        |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (input (x a)) /
          ordinaryCenterScale D i nz l (x a)^(p-q)| ≤ K := by
  obtain ⟨ok,pos,_,_,_,_⟩ := D.leading_normalization calculus i nz
  obtain ⟨r,M,hr,hM,bound⟩ := D.history.words_near (D.division i nz) ok pos 0 1
  obtain ⟨t,ht,room⟩ := room_of_restriction
    (D.history.packet_result _ (Option.some_get ok).symm).1 D.anchors 1
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x s track inside
  have free : ∀ᶠ a in atTop, x a ∈ frozenSlice (id : Fin D.k → Fin D.k) x a :=
    Eventually.of_forall fun a => frozenSlice_anchor _ _ a
  have near : Tendsto (fun a => x a-x a) atTop (𝓝 0) := by simp
  filter_upwards [track.segment_near inside free near hr,track.segment_near inside free near ht,
    track.1.eventually room,track.1.eventually bound,inside] with a h₁ h₂ ha hb hx q hq
  have mem := left_mem_segment ℝ (x a) (x a)
  obtain ⟨here,ord,close⟩ := h₂ (x a) mem
  have adm := ha (x a) here ord close
  have quotient : |(D.slots i).value (x a) / D.field.monomial (D.firstExponent i nz) (x a)| ≤ M := by
    have test := hb (x a) adm (h₁ _ mem).2.1 close [] (by simp)
    change |D.history.value (D.division i nz) (x a)| ≤ M at test
    rwa [D.division_value] at test
  let f : Y.Expression := .base (Fin.last Y.d)
  let σ := ordinaryCenterScale D i nz l (x a)
  let v (k : Fin (p-1)) := ambientJet (List.replicate k.val (Fin.castAdd Y.k z))
    (Y.slots (Fin.last Y.d)).value (input (x a)) / σ^(p-k.val)
  have sum : ∑ k : Fin (p-1), v k ^ (2*(l/(p-k.val))) =
      (D.slots i).value (x a) / D.field.monomial (D.firstExponent i nz) (x a) := by
    rw [read _ hx,← ordinaryCenterScale_pow D i nz hl]
    let term (j : ℕ) := (ambientJet (List.replicate j (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (input (x a)) / σ^(p-j)) ^ (2*(l/(p-j)))
    change ∑ k : Fin (p-1), term k.val = _
    rw [Fin.sum_univ_eq_sum_range term (p-1)]
    exact (PacketFormula.center_quotient f z (fun i => (Y.slots i).value)
      Y.field.scale multiple (input (x a)) σ).symm
  let j : Fin (p-1) := ⟨q,hq⟩
  have term : v j ^ (2*(l/(p-j.val))) ≤ M := calc
    _ ≤ ∑ j : Fin (p-1), v j ^ (2*(l/(p-j.val))) :=
      Finset.single_le_sum (fun j _ => (even_two_mul _).pow_nonneg _) (Finset.mem_univ j)
    _ ≤ M := by rw [sum]; exact (le_abs_self _).trans quotient
  have divPos : 0 < l / (p-j.val) :=
    Nat.div_pos (Nat.le_of_dvd hl (multiple _ (by omega) (by omega))) (by omega)
  change |v j| ≤ max M 1
  by_cases small : |v j| ≤ 1
  · exact small.trans (le_max_right _ _)
  · have cmp := le_self_pow₀ (le_of_not_ge small) (by omega : 2*(l/(p-j.val)) ≠ 0)
    rw [pow_mul,sq_abs,← pow_mul] at cmp
    exact cmp.trans (term.trans (le_max_left _ _))

#print axioms ordinary_coefficient_read

end Hilbert16.CleanRoom.InductionCases
