import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.BoundedNumerical
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.UnboundedVisible
/-! # The polynomial read on the selected center clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z I E : Endpoint source}

/-- Read the center as the actual stored even sum of the normalized
field on its earlier independent inputs, including the final selection. -/
theorem projected.center_formula_read {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) :
    Reached source fun Y => ∃ (z : Fin Y.n) (prior : Y.Earlier Z),
      axis X i p Y z ∧ ∀ x ∈ Z.field.core.realDomain,
        (Z.slots j).value x = Y.history.value ((PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1))
          (Y.inputAt Z prior x) := by
  obtain ⟨_,_,_,_,_,_,TagY,mY,kY,nY,dY,FY,bY,YY,BY,HY,
    TagW,mW,kW,nW,dW,FW,bW,YW,BW,HW,TagJ,mJ,kJ,nJ,dJ,FJ,bJ,YJ,BJ,HJ,
    z,j₀,a,b,u,start,step,pick,axis,center,dim,dimY,slot,slot',steps,sectionSteps,tail,read⟩ := h
  let Y := HY.endpoint
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k :=
    (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
  obtain ⟨rest,eq,_⟩ := tail
  have stored : Z.instructions[Y.instructions.length]? = some (.absorb f) := by
    rw [eq,sectionSteps,steps]
    simp only [Y,f,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
      List.cons_append,List.nil_append,List.getElem?_cons_zero]
  let prior := (start.trans step).trans pick
  apply Y.reached
  exact ⟨z,prior,axis,prior.stored f stored j (slot'.trans slot)⟩

/-- On any prescribed subsequence of a visible center realization, the
lower coefficients of the normalized field have simultaneous limits
after one further selection. At least one of these limits is nonzero.
The input map used in the derivatives precedes the section, while the
scale is read on the actual completed center, including its retest. -/
theorem projected.selected_coefficients {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w)
    (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
    (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero)
    (unit : E.UnitAt (C.outputSlot j ok.1.slots))
    (t : ℕ → ℕ) (ht : StrictMono t) :
    Reached source fun Y =>
      ∃ (z : Fin Y.n) (prior : Y.Earlier Z) (v : ℕ → ℕ) (γ : ℕ → ℝ),
        axis X i p Y z ∧ StrictMono v ∧ (∃ i < p-1, γ i ≠ 0) ∧
        ∀ q < p-1, Tendsto (fun a =>
          ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
            (Y.inputAt Z prior (Z.anchors.point (C.index (t (v a))))) /
          centerScale E (C.outputSlot j ok.1.slots) nz l (t (v a)) ^ (p-q))
          atTop (𝓝 (γ q)) := by
  have hl := h.2.2.2.1
  have multiple := h.2.2.2.2.1
  obtain ⟨Tag,M,K,N,d,G,b,Y,B,H,z,prior,axis,read⟩ := h.center_formula_read
  let Y' := H.endpoint
  let f : PacketFormula (Y'.d+1) Y'.n Y'.m Y'.k := .base (Fin.last Y'.d)
  let σ := centerScale E (C.outputSlot j ok.1.slots) nz l
  let x (a : ℕ) := Y'.inputAt Z prior (Z.anchors.point (C.index (t a)))
  let v (a : ℕ) (q : Fin (p-1)) :=
    ambientJet (List.replicate q.val (Fin.castAdd Y'.k z)) (Y'.slots (Fin.last Y'.d)).value (x a) /
      σ (t a) ^ (p-q.val)
  have samples (a : ℕ) : E.samples (C.outputSlot j ok.1.slots) (t a) =
      Y'.history.value (f.centerSum z p l (p-1)) (x a) := by
    change (E.slots (C.outputSlot j ok.1.slots)).value (E.anchors.point (t a)) = _
    rw [ok.1.values j _ (E.anchors.admissible _),ok.1.exact_hit]
    exact read _ (Z.anchors.admissible _)
  have sum (a : ℕ) : ∑ q : Fin (p-1), v a q ^ (2*(l/(p-q.val))) =
      E.samples (C.outputSlot j ok.1.slots) (t a) / σ (t a) ^ (2*l) := by
    rw [samples]
    let term (q : ℕ) := (ambientJet (List.replicate q (Fin.castAdd Y'.k z))
      (Y'.slots (Fin.last Y'.d)).value (x a) / σ (t a) ^ (p-q)) ^ (2*(l/(p-q)))
    change ∑ q : Fin (p-1), term q.val = _
    rw [Fin.sum_univ_eq_sum_range term (p-1)]
    exact (PacketFormula.center_quotient f z (fun i => (Y'.slots i).value)
      Y'.field.scale multiple (x a) (σ (t a))).symm
  obtain ⟨B,hB,bound⟩ := unit_center_bound E (C.outputSlot j ok.1.slots) l hl unit nz
  have sumBound : ∀ᶠ a in atTop, ∑ q : Fin (p-1), v a q ^ (2*(l/(p-q.val))) ≤ B := by
    filter_upwards [ht.tendsto_atTop.eventually bound] with a ha
    rw [sum]
    exact (div_le_iff₀ (pow_pos (centerScale_pos E _ nz l _) _)).mpr ((le_abs_self _).trans ha)
  obtain ⟨v',γ,hv,lim⟩ := normalized_coefficients_select hl
    (fun q => multiple _ (by have := q.isLt; omega) (by omega)) v sumBound
  let γ' (q : ℕ) := if hq : q < p-1 then γ ⟨q,hq⟩ else 0
  have limits : ∀ q < p-1, Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd Y'.k z)) (Y'.slots (Fin.last Y'.d)).value (x (v' a)) /
        σ (t (v' a)) ^ (p-q)) atTop (𝓝 (γ' q)) := by
    intro q hq
    simpa [γ',hq,Function.comp_def,v] using tendsto_pi_nhds.mp lim ⟨q,hq⟩
  obtain ⟨c,hc,quotient⟩ := E.unit_quotient _ unit nz
  have center : Tendsto (fun a =>
      (((f.centerSum z p l (p-1)).eval (fun i => (Y'.slots i).value) Y'.field.scale (x (v' a)) /
        σ (t (v' a)) ^ (2*l) : ℝ) : ℂ)) atTop (𝓝 c) := by
    refine (quotient.comp (ht.comp hv).tendsto_atTop).congr ?_
    intro a
    change ((E.samples (C.outputSlot j ok.1.slots) (t (v' a)) /
      E.leadingSize (C.outputSlot j ok.1.slots) nz (t (v' a)) : ℝ) : ℂ) = _
    rw [samples,← centerScale_pow E _ nz hl]
    rfl
  have surviving := PacketFormula.surviving_coefficient f z (fun i => (Y'.slots i).value)
    Y'.field.scale multiple hl (x ∘ v') (σ ∘ t ∘ v') γ' limits hc center
  exact H.endpoint.reached _ ⟨z,prior,v',γ',axis,hv,surviving,limits⟩

#print axioms projected.center_formula_read
#print axioms projected.selected_coefficients

end Hilbert16.CleanRoom.InductionCases
