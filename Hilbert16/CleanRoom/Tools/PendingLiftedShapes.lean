import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionPlacementCompose
import Hilbert16.CleanRoom.Tools.RetainedAffineComposition
import Hilbert16.FlagSequences.ExponentTransport
/-! # The prescribed pending list under a further thickness

A subsequent thickness preserves earlier active equations, logarithmic
remainders and exponents through the retained trailing coordinate
block. An earlier pending rotation acts beyond one additional outer
parameter, and every previously chosen thickness uses the same
realized width. Source: `05-elimination.tex:653–673,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source}

/-- The ordinary input count before a structural change. -/
def Shape.inputArity {m k : ℕ} : Shape m k → ℕ
  | .affine (n := l) .. | .block (n := l) .. => l
  | .regular (n := l) .. | .scaling (n := l) .. | .thickness (n := l) ..
  | .promotion (n := l) .. | .restrict l => l+1

/-- Extending an already retained active shape at the same flag
preserves the specified original operation. -/
theorem Shape.extended.lifted {node : Fin I.m ↪o Fin J.m} {free : Fin I.k ↪o Fin J.k}
    {a : Shape I.m I.k} {b c : Shape J.m J.k}
    (h : Shape.extended node free a b) (h' : b.lifted c) : Shape.extended node free a c := by
  cases a <;> cases b <;> try exact False.elim h
  all_goals cases c <;> try exact False.elim h'
  case promotion.promotion.promotion =>
    obtain ⟨exp,eq,retains⟩ := h'
    have comp := h.1.trans retains
    have read : (Fin.cast eq ∘ free : Fin I.k → Fin J.k) = free := by
      funext i
      change Fin.cast eq (free i) = free i
      exact Fin.cast_eq_self _
    rw [read] at comp
    exact ⟨comp,h.2.trans (eq_of_heq exp)⟩
  all_goals simp only [Shape.extended,Shape.lifted] at h h' ⊢
  all_goals first
    | exact h.trans h'
    | exact ⟨h.1.trans h'.1,h.2.trans h'.2⟩
    | obtain ⟨σ,first,retained⟩ := h
      obtain ⟨τ,next,retained'⟩ := h'
      exact ⟨σ.trans τ,trailing_embedding_trans first next,retained.trans retained'⟩
    | exact ⟨h.1.trans h'.1,h.2.1.trans (eq_of_heq h'.2.1),h.2.2.trans h'.2.2⟩
    | exact ⟨h.1.trans h'.1,h.2.1.trans (eq_of_heq h'.2.1),h'.2.2⟩
    | exact ⟨h.1.trans h'.1,h.2.1.trans (eq_of_heq h'.2.1),h'.2.2.symm.trans h.2.2⟩

/-- A paired lifted shape has exactly one more ordinary input for
the inherited-floor thickness, as determined by the actual histories. -/
def Shape.thicknessLifted {m k m' k' : ℕ} (a : Shape m k) (b : Shape m' k') : Prop :=
  a.lifted b ∧ b.inputArity = a.inputArity+1

/-- The extra leading parameter increases the outer count in each
pending rotation by one, preserving the other prescriptions. -/
theorem PendingStep.permits.under_lift {p : Retention I J} {w : StageWidth J}
    {step : PendingStep I.m I.k} {a b : Shape J.m J.k}
    (h : step.permits p w a) (lift : a.thicknessLifted b) :
    step.underThickness.permits p w b := by
  cases step with
  | thickness =>
    cases a <;> try exact False.elim h
    cases b <;> try exact False.elim lift.1
    simp only [PendingStep.underThickness,PendingStep.permits,Shape.thicknessLifted,Shape.lifted] at h lift ⊢
    exact (eq_of_heq lift.1.2.1).symm.trans h
  | reorder outer =>
    cases a <;> try exact False.elim h
    cases b <;> try exact False.elim lift.1
    obtain ⟨⟨σ,order,keep⟩,arity⟩ := lift
    simp only [Shape.inputArity] at arity
    subst_vars
    apply h.under_one keep
    intro i
    rw [order]
    omega
  | active a =>
    exact Shape.extended.lifted h lift.1

#print axioms Shape.extended.lifted
#print axioms PendingStep.permits.under_lift

end Hilbert16.CleanRoom
