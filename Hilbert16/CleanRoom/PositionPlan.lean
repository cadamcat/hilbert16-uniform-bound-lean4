import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlanExists
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The finite arithmetic at each actual position

Use the exponent table of the prefix just before the store.
Each whole nonnegative term is on the initial reverse list.
Every inverted term is paired with the opposite exponent on
that same list, with its charge in the old inventory.
Source: `05-elimination.tex:264–281,283–317,452–461,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y J D : Endpoint source}
  {q : Position source (D.n + D.k)} {C : Segment Y J D}

theorem Segment.plan_at (ha : a ≤ C.shape.length) (mem : q ∈ C.interval a)
    (same : q.before.m = J.m) (f : PacketFormula (q.before.d + 1) q.before.n q.before.m q.before.k)
    (store : q.instruction = .absorb f) :
    ∃ S, PacketFormula.Plan (Factors.named q.before.m q.before.instructions) f S ∧
      PacketFormula.within S (f.exposed q.before.instructions).exponents ∧
      ∀ γ ∈ S,
        (0 ≤ exponentOfCoordinates q.before.m γ →
          ∃ i, C.reverseExponents.get i = γ ∘ Fin.cast same.symm) ∧
        (exponentOfCoordinates q.before.m γ < 0 →
          ∃ i, C.reverseExponents.get i = -(γ ∘ Fin.cast same.symm) ∧
            C.reverseExponents.get i ∈ Factors.inventory J.F J.instructions C.changes) := by
  obtain ⟨S, plan, cover⟩ := f.plan_exists _ q.before.named_order
  exact ⟨S, plan, cover, fun γ hγ =>
    ⟨Segment.reverse_whole ha mem same f store γ (Or.inr (cover.1 γ hγ)),
      Segment.reverse_divisor mem same f store γ (cover.1 γ hγ)⟩⟩

#print axioms Segment.plan_at

end Hilbert16.CleanRoom
