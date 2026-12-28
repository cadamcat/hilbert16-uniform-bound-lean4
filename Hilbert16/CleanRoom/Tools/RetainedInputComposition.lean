import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # Two successive passive insertions

The composite embeds the original independent coordinates and keeps
the zero coefficients on all newly inserted nodes. Source:
`02-flags.tex:94–130`, `04-calculus.tex:1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} (p : Retention E D) (q : Retention D J)

/-- The two actual retained embeddings define a retention of the
original inputs in the final chart. -/
def compose : Retention E J where
  node := OrderEmbedding.ofStrictMono (q.node ∘ p.node) (q.node.strictMono.comp p.node.strictMono)
  free := OrderEmbedding.ofStrictMono (q.free ∘ p.free) (q.free.strictMono.comp p.free.strictMono)
  ordinary := ⟨q.ordinary ∘ p.ordinary,q.ordinary.injective.comp p.ordinary.injective⟩
  slot := p.slot.trans q.slot
  zero := by
    change q.slot (p.slot 0) = 0
    rw [p.zero,q.zero]
  base i := (q.base (p.ordinary i)).trans (p.base i)
  original i := by
    change q.node (p.node (E.oldNode i)) = J.oldNode i
    rw [p.original,q.original]
  oldFree i := by
    change q.free (p.free (E.oldFree i)) = J.oldFree i
    rw [p.oldFree,q.oldFree]
  freeNode i := by
    change q.node (p.node (E.F.freeNode i)) = J.F.freeNode (q.free (p.free i))
    rw [p.freeNode,q.freeNode]
  dependent i h := q.dependent _ (p.dependent i h)
  coefficients i h j := (q.coefficients _ (p.dependent i h) _).trans (p.coefficients i h j)
  unused i h j fresh := by
    change J.F.coefficient (q.node (p.node i)) j = 0
    by_cases keep : j ∈ range q.node
    · obtain ⟨a,rfl⟩ := keep
      rw [q.coefficients _ (p.dependent i h)]
      apply p.unused i h a
      rintro ⟨l,rfl⟩
      exact fresh ⟨l,rfl⟩
    · exact q.unused _ (p.dependent i h) j keep

/-- The composite ordinary block is still passive, with exactly the
sum of the two dimension increases. -/
theorem compose_passive (hp : p.Passive) (hq : q.Passive) : (p.compose q).Passive := by
  have hd : E.n ≤ D.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have hj : D.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  constructor
  · intro j
    change (q.ordinary (p.ordinary j)).val = J.n - E.n + j.val
    rw [hq.1,hp.1]
    omega
  · intro j h
    by_cases retained : j ∈ range q.ordinary
    · obtain ⟨i,rfl⟩ := retained
      rw [q.base]
      apply hp.2 i
      rintro ⟨u,rfl⟩
      exact h ⟨u,rfl⟩
    · exact hq.2 j retained

theorem compose_position : (p.compose q).position = q.position ∘ p.position := by
  funext i
  induction i using Fin.addCases <;> simp [compose,position]

theorem compose_project {𝕜 : Type} : (p.compose q).project (𝕜 := 𝕜) = p.project ∘ q.project := by
  funext x i
  induction i using Fin.addCases <;> simp [compose,project]

#print axioms compose
#print axioms compose_passive
#print axioms compose_position
#print axioms compose_project

end Hilbert16.CleanRoom.Retention
