import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalSectionUniqueness
import Hilbert16.CleanRoom.Tools.PromotionCenterMemberBounds
import Hilbert16.CleanRoom.Tools.PromotionRegularAxis
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
import Hilbert16.CleanRoom.Tools.UnboundedSection
/-! # The original normalized field on the actual projected section

The last regular chart and its section are uniquely identified by
chronology. Its two stored expressions give the lower Taylor bounds
on every admitted input of the selected lower field.
Source: `05-elimination.tex:710–748,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y W J Z : Endpoint source}
  {i : Fin (X.d+1)} {j : Fin (Z.d+1)} {r l : ℕ} {z : Fin Y.n}
  {s : ℕ → ℕ} {w : ℕ → ℝ}

/-- The selected projected section has the same normalized axis
and the same literal regular replacement as its original witness. -/
theorem projected.axis_data_at_section (h : projected X i r Z j l s w)
    (axisH : axis X i r Y z) (start : Y.Earlier W) (step : W.Earlier J)
    (pick : J.Earlier Z) (sect : SectionOf W J)
    (tail : List Instruction) (steps : Z.instructions = J.instructions ++ tail)
    (only : ∀ c ∈ tail, c = .select) :
    ∃ (b : Space J.n) (u : Space 1), Y.n = J.n+1 ∧ j.val = Y.d+1 ∧
      W.instructions = Y.instructions ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last J.n))^[r-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J.n+1) Y.m Y.k)) := by
  obtain ⟨_,_,_,_,_,_,raw⟩ := h
  apply Reached.elim raw
  intro Y' hY
  apply Reached.elim hY
  intro W' hW
  apply Reached.elim hW
  intro J' hJ
  obtain ⟨z',j',a,b,u,start',step',pick',axis',_,dimJ',dimY',slot,slot',stored,sectionEq,
    ⟨tail',steps',only'⟩,_⟩ := hJ
  have sect' := SectionOf.of_restrict step' sectionEq
  obtain ⟨sameJ,sameW⟩ := pick.unique_section_before_selects pick' sect sect' tail steps only tail' steps' only'
  subst J'
  subst W'
  have len : Y.path.length = Y'.path.length := by
    obtain ⟨_,_,_,_,_,_,_,h⟩ := axisH
    obtain ⟨_,_,_,_,_,_,_,h'⟩ := axis'
    have e := congrArg List.length h
    have e' := congrArg List.length h'
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_cons,List.length_nil] at e e'
    omega
  let h := (start.trans step).trans pick
  let h' := (start'.trans step').trans pick'
  have sameY : Y = Y' := h.atStep_length.symm.trans ((congrArg Z.atStep len).trans h'.atStep_length)
  subst Y'
  have sameZ : z' = z := Fin.ext (by have h := axisH.2.2.2.1; have h' := axis'.2.2.2.1; omega)
  subst z'
  subst a
  exact ⟨b,u,dimY',slot'.trans slot,stored⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The even sum bounds the lower Taylor coefficients at each
admitted projected input. The remaining coefficient is exactly
zero by the actual regular equation and the zero section. -/
theorem projected_axis_lower_at_point (axisH : axis X i r Y z) (hr : 0 < r)
    (b : Space J.n) (u : Space 1) (dim : Y.n = J.n+1) (slot : j.val = Y.d+1)
    (start : Y.Earlier W) (step : W.Earlier J) (pick : J.Earlier Z) (sect : SectionOf W J)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last J.n))^[r-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J.n+1) Y.m Y.k)))
    (tail : List Instruction) (steps : Z.instructions = J.instructions ++ tail)
    (lpos : 0 < l) (multiple : ∀ t, 1 ≤ t → t ≤ r → t ∣ l)
    (x : Space (Z.n+Z.k)) (hx : x ∈ Z.field.core.realDomain) (ρ : ℝ) (positive : 0 < ρ) (M : ℕ)
    (bound : |(Z.slots j).value x| ≤ ρ ^ (M*(2*l))) :
    ∀ q < r,
      |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt Z ((start.trans step).trans pick) x)| ≤ ρ ^ (M*(r-q)) := by
  let earlier := (start.trans step).trans pick
  have sumRead : Z.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))) := by
    rw [steps,sect.2.2.2.2,stored]
    simp only [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,List.singleton_append]
    rfl
  intro q hq
  by_cases small : q < r-1
  · have read := earlier.stored ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) sumRead j slot x hx
    have hb := (le_abs_self _).trans bound
    rw [read] at hb
    exact PacketFormula.derivative_le_of_coarse (.base (Fin.last Y.d)) z multiple lpos q small
      (Y.inputAt Z earlier x) positive.le M hb
  · obtain rfl : q = r-1 := by omega
    have coord := center_coordinate b u dim axisH.2.2.2.1 start (step.trans pick) stored x hx
    have last : J.n < W.n := by have := sect.1; omega
    obtain ⟨_,_,_,_,zero⟩ := Endpoint.restrict_inputAt step sect.2.2.2.2
    rw [show (start.trans step).trans pick = start.trans (step.trans pick) from Subsingleton.elim _ _,coord,
      Endpoint.inputAt_trans step pick,Function.comp_apply,InputPlace.read,dite_eq_left last,
      zero _ _ rfl,abs_zero]
    exact pow_nonneg positive.le _

#print axioms projected.axis_data_at_section
#print axioms projected_axis_lower_at_point

end Hilbert16.CleanRoom.InductionCases
