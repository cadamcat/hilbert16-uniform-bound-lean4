import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionSignedOriginal
/-! # The uniform ordinary bound from the promoted Taylor limit

To normalize a visible field, the Taylor estimate must hold on a
genuine ordinary neighborhood. Testing the limit on all actual
continuations with fixed free inputs suffices for that bound.
Source: `04-calculus.tex:561–586,607–615`, `05-elimination.tex:439–493,755–790,818–869`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  (E : Endpoint source)

/-- A common numerical limit on all actual fixed-free continuations
is a uniform bound on a fixed ordinary ball at the free anchors. -/
theorem boundedNear_of_suffix_limit (f : Space (E.n+E.k) → ℝ) (c : ℝ)
    (limit : ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      Tendsto (f ∘ E.inputAt Z tail ∘ Z.anchors.point) atTop (𝓝 c)) :
    PacketFormula.BoundedNear E.anchors.point E.b f := by
  let M := |c|+1
  have Mpos : 0 < M := by dsimp [M]; positivity
  obtain ⟨r,hr,ev⟩ := E.ordinary_of_suffix (fun y => |f y| ≤ M) (fun Z tail fixed => by
    have bound := (limit Z tail fixed).abs.eventually (gt_mem_nhds (lt_add_one |c|))
    exact bound.mono fun _ h => h.le)
  refine ⟨r,M,hr,Mpos,?_⟩
  filter_upwards [ev] with a ha t ht
  apply ha
  · have eq : E.field.ordinaryInput (Fin.append t (E.field.freeInput (E.anchors.point a))) = t :=
      funext fun _ => Fin.append_left _ _ _
    exact eq.symm ▸ mem_ball.mp ht
  · exact funext fun _ => Fin.append_right _ _ _

#print axioms boundedNear_of_suffix_limit

end Hilbert16.CleanRoom.Endpoint
