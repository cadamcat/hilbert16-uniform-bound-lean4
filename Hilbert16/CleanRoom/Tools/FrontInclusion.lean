import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # Inclusion of the room after a front run

A retest may begin with cofinal selections and product cuts of its
inputs. After such a front run every point of the new room projects
into the room of the first chart of the old calculation. A cut to the
preimage of that room contains the anchors, so the inclusion costs no
compared point. An unchanged start is included with no front run, and
inclusion composes along a replay of the first front run.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

/-- After a front run of selections and product cuts of the retest `J`,
every point of the room projects, with the same insertion, into the
room of the first chart of the old calculation `I`.
Source: `03-separation.tex:91–93`, `05-elimination.tex:233–239,254–262`. -/
def FrontIncluded {I J : Endpoint source} (p : Retention I J) : Prop :=
  ∃ (Q : Endpoint source) (g : Retention I.first Q), Q.FrontOf J ∧ p.sameInsertion g ∧
    MapsTo g.project Q.field.core.realDomain I.first.field.core.realDomain

private theorem refl_heq {a a' : ℕ} (h : a = a') :
    HEq (OrderIso.refl (Fin a)).toOrderEmbedding (OrderIso.refl (Fin a')).toOrderEmbedding := by
  subst h
  rfl

/-- An unchanged start is included: its first chart is its own front run. -/
theorem identity_frontIncluded (X : Endpoint source) : (Retention.identity X).FrontIncluded := by
  have frame := X.first_frame
  have hm : X.first.m = X.m := congrArg Sigma.fst frame
  have hk : X.first.k = X.k := congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) frame
  refine ⟨X.first, Retention.identity X.first, ⟨X.first_earlier, ?_⟩,
    ⟨refl_heq hm, refl_heq hk, ⟨fun i => by simp [Retention.identity], ?_⟩, by omega⟩, ?_⟩
  · intro i hi
    simp [Endpoint.instructions, X.first_empty] at hi
  · intro j hj
    exact (hj ⟨j, rfl⟩).elim
  · intro x hx
    rw [Retention.identity_project]
    exact hx

private theorem trans_heq {a a' b b' c c' : ℕ} (aEq : a = a') (bEq : b = b') (cEq : c = c')
    {f : Fin a ↪o Fin b} {g : Fin b ↪o Fin c} {f' : Fin a' ↪o Fin b'} {g' : Fin b' ↪o Fin c'}
    (fst : HEq f' f) (snd : HEq g' g) : HEq (f'.trans g') (f.trans g) := by
  subst a' b' c'
  rw [eq_of_heq fst, eq_of_heq snd]

/-- Two comparisons with the insertions of two successive retests give
one with the insertion of the composite retest. -/
private theorem sameInsertion_compose {E D J E' D' J' : Endpoint source} {p : Retention E D}
    {q : Retention D J} {p' : Retention E' D'} {q' : Retention D' J'}
    (first : p.sameInsertion p') (second : q.sameInsertion q')
    (old : E'.Earlier E) (middle : D'.Earlier D) (last : J'.Earlier J) :
    (p.compose q).sameInsertion (p'.compose q') := by
  have em : E.m = E'.m := (congrArg Sigma.fst old.frame_eq).symm
  have dm : D.m = D'.m := (congrArg Sigma.fst middle.frame_eq).symm
  have jm : J.m = J'.m := (congrArg Sigma.fst last.frame_eq).symm
  have ek : E.k = E'.k := (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) old.frame_eq).symm
  have dk : D.k = D'.k := (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) middle.frame_eq).symm
  have jk : J.k = J'.k := (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) last.frame_eq).symm
  have ed : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have dj : D.n ≤ J.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have ed' : E'.n ≤ D'.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p'.ordinary
  have dj' : D'.n ≤ J'.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q'.ordinary
  have add := first.2.2.2
  have add' := second.2.2.2
  exact ⟨trans_heq em dm jm first.1 second.1, trans_heq ek dk jk first.2.1 second.2.1,
    p'.compose_passive q' first.2.2.1 second.2.2.1, by omega⟩

/-- Inclusion composes along a replay of the first front run: if every
front run of the first retest is replayed by a front run of the second
retest whose room projects into it, the composite retest is included.
Source: `05-elimination.tex:233–239,254–262,793–816`. -/
theorem FrontIncluded.compose {X I J : Endpoint source} {p : Retention X I} {q : Retention I J}
    (hp : p.FrontIncluded)
    (replay : ∀ Q : Endpoint source, Q.FrontOf I → ∃ (Q' : Endpoint source) (h : Retention Q Q'),
      Q'.FrontOf J ∧ q.sameInsertion h ∧
        MapsTo h.project Q'.field.core.realDomain Q.field.core.realDomain) :
    (p.compose q).FrontIncluded := by
  obtain ⟨Q, g, front, ins, maps⟩ := hp
  obtain ⟨Q', h, front', ins', maps'⟩ := replay Q front
  refine ⟨Q', g.compose h, front',
    sameInsertion_compose ins ins' X.first_earlier front.1 front'.1, ?_⟩
  rw [compose_project]
  exact maps.comp maps'

end Retention

#print axioms Retention.identity_frontIncluded
#print axioms Retention.FrontIncluded.compose

end Hilbert16.CleanRoom
