import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RetainedInstructionCosts
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.FlagSequences.ExponentTransport
/-! # The finite scan of factors in a matched history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

namespace Factors

variable {m M k K : ℕ} (F : FlagSignature m k) (G : FlagSignature M K)
    (e : Fin m ↪o Fin M)

def SameNames (ps qs : List Instruction) : Prop :=
  ∀ l, named M qs l = (named m ps l).map (extendScaleCoefficient e)

def MatchedFactorStep (i j : Instruction) : Prop :=
  ∀ ps qs, SameNames e ps qs →
    SameNames e (ps ++ [i]) (qs ++ [j]) ∧
    ∀ γ ∈ charge G qs j, ∃ μ ∈ charge F ps i, γ = extendScaleCoefficient e μ

/-- After a finite sequence of paired stores, the named monomials
still agree and all the inverted charges still have old origins. -/
theorem matched_scan {as bs : List Instruction}
    (h : List.Forall₂ (MatchedFactorStep F G e) as bs)
    (ps qs : List Instruction) (names : SameNames e ps qs) :
    SameNames e (ps ++ as) (qs ++ bs) ∧
    ∀ γ ∈ scan G qs bs, ∃ μ ∈ scan F ps as, γ = extendScaleCoefficient e μ := by
  induction h generalizing ps qs with
  | nil => exact ⟨by simpa using names,by simp [scan]⟩
  | @cons i j as bs step tail ih =>
    obtain ⟨names',charges⟩ := step ps qs names
    obtain ⟨last,rest⟩ := ih (ps ++ [i]) (qs ++ [j]) names'
    refine ⟨by simpa only [List.append_assoc,List.singleton_append] using last,?_⟩
    intro γ member
    rcases List.mem_append.mp member with first | later
    · obtain ⟨μ,hm,eq⟩ := charges γ first
      exact ⟨μ,List.mem_append_left _ hm,eq⟩
    · obtain ⟨μ,hm,eq⟩ := rest γ later
      exact ⟨μ,List.mem_append_right _ hm,eq⟩

end Factors

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D U V : Endpoint source}

namespace Retention

/-- The factor comparison uses the unchanged flag throughout a
history, independently of its ordinary dimension at a stage. -/
theorem matched_factor_step_of_frames (p : Retention E D) (g : Retention U V)
    (old : U.frame = E.frame) (new : V.frame = D.frame)
    (same : p.sameInsertion g) (count : U.d = V.d) {i j : Instruction} (step : g.step i j) :
    Factors.MatchedFactorStep E.F D.F p.node i j := by
  obtain ⟨TE,ME,KE,NE,dE,FE,bE,YE,BE,HE⟩ := E
  obtain ⟨TD,MD,KD,ND,dD,FD,bD,YD,BD,HD⟩ := D
  obtain ⟨TU,MU,KU,NU,dU,FU,bU,YU,BU,HU⟩ := U
  obtain ⟨TV,MV,KV,NV,dV,FV,bV,YV,BV,HV⟩ := V
  change (⟨MU,KU,FU⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨ME,KE,FE⟩ at old
  change (⟨MV,KV,FV⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨MD,KD,FD⟩ at new
  cases old
  cases new
  rw [← eq_of_heq same.1]
  intro ps qs names
  exact ⟨g.named_after_matched_step count step ps qs names,
    fun _ member => g.charge_of_matched_step count step ps qs names member⟩

theorem StageReceipts.factor_steps {p : Retention E D} {skip : ℕ}
    (h : p.StageReceipts skip) (bound : skip ≤ 1)
    (selected : skip = 1 → D.instructions[0]? = some .select) :
    List.Forall₂ (Factors.MatchedFactorStep E.F D.F p.node) E.instructions (D.instructions.drop skip) := by
  rw [Endpoint.instructions,Endpoint.instructions,← List.map_drop,
    List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply List.forall₂_iff_get.mpr
  refine ⟨h.length_eq,?_⟩
  intro a ha hb
  obtain ⟨g,s,stage,same,step⟩ := (List.forall₂_iff_get.mp h).2 a ha hb
  have left : E.path[a] ∈ E.path := List.getElem_mem _
  have right : (D.path.drop skip)[a] ∈ D.path :=
    List.mem_of_mem_drop (List.getElem_mem _)
  have getOld : E.path[a]? = some E.path[a] := List.getElem?_eq_getElem ha
  have getNew : D.path[a+skip]? = some (D.path.drop skip)[a] := by
    rw [Nat.add_comm a skip,← List.getElem?_drop,List.getElem?_eq_getElem hb]
  have names := h.count_at bound selected a
  rw [show E.atStep a = E.path[a].before by simp [Endpoint.atStep,getOld],
    show D.atStep (a+skip) = (D.path.drop skip)[a].before by
      simp only [Endpoint.atStep,getNew]
      rfl] at names
  exact p.matched_factor_step_of_frames g
    (Endpoint.before_earlier left).frame (Endpoint.before_earlier right).frame same names step

/-- Charges of a structural suffix on the matched history come
from the actual old suffix. The optional initial selection
contributes no named monomials. -/
theorem StageReceipts.scan_suffix {p : Retention E D} {skip : ℕ}
    (h : p.StageReceipts skip) (bound : skip ≤ 1)
    (selected : skip = 1 → D.instructions[0]? = some .select)
    (a : ℕ) (ha : a ≤ E.instructions.length) :
    ∀ γ ∈ Factors.scan D.F (D.instructions.take (a+skip)) (D.instructions.drop (a+skip)),
      ∃ μ ∈ Factors.scan E.F (E.instructions.take a) (E.instructions.drop a),
        γ = extendScaleCoefficient p.node μ := by
  have steps := h.factor_steps bound selected
  have first : Factors.SameNames p.node [] (D.instructions.take skip) := by
    intro l
    cases skip with
    | zero => rfl
    | succ skip =>
      have eq : skip = 0 := by omega
      subst skip
      have read := selected rfl
      cases hd : D.instructions with
      | nil => simp [hd] at read
      | cons i tail =>
        simp only [hd,List.getElem?_cons_zero,Option.some.injEq] at read
        subst i
        simp [hd,Factors.named,Factors.remember]
  have take := List.forall₂_take a steps
  obtain ⟨names,_⟩ := Factors.matched_scan E.F D.F p.node take [] (D.instructions.take skip) first
  have eq : D.instructions.take skip ++ (D.instructions.drop skip).take a =
      D.instructions.take (a+skip) := by
    rw [List.take_drop,Nat.add_comm skip a]
    have take : (D.instructions.take (a+skip)).take skip = D.instructions.take skip := by
      rw [List.take_take,min_eq_left (by omega : skip ≤ a+skip)]
    rw [← take,List.take_append_drop]
  rw [List.nil_append,eq] at names
  have tail := List.forall₂_drop a steps
  rw [List.drop_drop,Nat.add_comm skip a] at tail
  exact (Factors.matched_scan E.F D.F p.node tail _ _ names).2

end Retention

#print axioms Retention.StageReceipts.scan_suffix

end Hilbert16.CleanRoom
