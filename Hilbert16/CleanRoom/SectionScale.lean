import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Scales across the restriction to the zero section

The restriction to the zero section is a change of ordinary variables, so
the scales of the section chart are those of the augmented chart at the
inserted point. A monomial of the section chart at the common inputs of a
point is therefore the same monomial of the augmented chart at that point
with its transverse input set to zero.
Source: `05-elimination.tex:233–245,254–262`, `04-calculus.tex:95–109`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- If the last instruction of a chain restricts to the zero section, its
scales are the earlier scales at the inserted point. -/
theorem StageChain.restrict_scale {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k}
    {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (a : ℕ) :
    ∀ (ps : List (Position source (n + k))) (p : Position source (n + k)),
      H.path = ps ++ [p] → p.instruction = .restrict a →
      p.before.m = m ∧ ∀ (hm : p.before.m = m), ∀ x ∈ (Y 0).core.realDomain, ∀ i : Fin m,
        (Y 0).scale x i = p.before.field.scale (p.input x) (Fin.cast hm.symm i) := by
  induction H with
  | start _ _ =>
    intro ps p h
    simp [StageChain.path] at h
  | absorb H r f _ ok _ can _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | move H M ok points _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases M with
    | affine => cases hi
    | passive => cases hi
    | «section» n' =>
      cases hi
      refine ⟨rfl, fun hm x hx i => ?_⟩
      have step := ((Move.calculate _ _).get ok).property.2 0
      rw [RealPacketField.scale_eq_real _ x hx]
      exact congrFun (step.2.2.1 x hx).2 i
  | implicit H idx r reg ok s _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | adjust H _ _ _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | narrow H U W _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | subsequence H s _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi

namespace Endpoint

/-- Across a final restriction to the zero section, the scales are the
earlier scales at the inserted point. -/
theorem restrict_scale {I J : Endpoint source} (h : I.Earlier J) {a : ℕ}
    (instr : J.instructions = I.instructions ++ [.restrict a]) :
    I.m = J.m ∧ ∀ (hm : I.m = J.m), ∀ x ∈ J.field.core.realDomain, ∀ i : Fin J.m,
      J.field.scale x i = I.field.scale (I.inputAt J h x) (Fin.cast hm.symm i) := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · have len := congrArg List.length instr
    simp at len
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have ord := J.ordered i p hi
    have len := congrArg List.length instr
    simp only [instructions, List.length_map, List.length_append, List.length_singleton] at len
    have hlt : i < J.path.length := by omega
    have hp' : J.path[i] = p := (List.getElem?_eq_some_iff.mp hi).2
    have hd : J.path.drop i = [p] := by
      rw [List.drop_eq_getElem_cons hlt, hp', List.drop_eq_nil_of_le (by omega)]
    have last : J.path = J.path.take i ++ [p] := by
      rw [← hd, List.take_append_drop]
    have hinst : p.instruction = .restrict a := by
      have e : J.instructions[i]? = some p.instruction := by
        simp only [instructions, List.getElem?_map, hi, Option.map_some]
      rw [instr, List.getElem?_append_right (by simp only [instructions, List.length_map]; omega)] at e
      simp only [instructions, List.length_map, ord, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at e
      exact e.symm
    obtain ⟨hm, sc⟩ := J.history.chain.restrict_scale a _ p last hinst
    refine ⟨hm, fun hm' x hx i => ?_⟩
    rw [inputAt_before hp]
    exact sc hm' x hx i

end Endpoint

namespace SectionOf

variable {I J : Endpoint source} (sec : SectionOf I J)

include sec in
/-- A monomial of the section chart at the common inputs of a point is
the same monomial of the augmented chart at that point with its
transverse input set to zero. -/
theorem monomial_project (proj : CommonInputs J I 1) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (w : Fin (I.n + I.k)) (hw : w.val = J.n) (hm : I.m = J.m) (γ : Space I.m)
    (y : Space (I.n + I.k)) (hy : proj.project y ∈ J.field.core.realDomain) :
    Real.exp (-(∑ i, γ (Fin.cast hm.symm i) * J.field.scale (proj.project y) i)) =
      I.history.value (.monomial γ) (transverseCenter w y) := by
  obtain ⟨-, sc⟩ := Endpoint.restrict_scale sec.2.2.2.1 sec.2.2.2.2
  have e : ∀ i, J.field.scale (proj.project y) i =
      I.field.scale (transverseCenter w y) (Fin.cast hm.symm i) := fun i => by
    rw [sc hm _ hy i, sec.inputAt_project proj lower w hw y]
  simp only [e]
  show Real.exp _ = Real.exp (-(∑ i, γ i * (I.slots 0).scale (transverseCenter w y) i))
  congr 2
  exact Fintype.sum_equiv (finCongr hm.symm) _ _ (fun i => rfl)

end SectionOf

#print axioms RealPacketField.scale_eq_real
#print axioms StageChain.restrict_scale
#print axioms Endpoint.restrict_scale
#print axioms SectionOf.monomial_project

end Hilbert16.CleanRoom
