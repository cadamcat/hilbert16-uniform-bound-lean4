import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedCompositeValid
import Hilbert16.CleanRoom.Tools.CompositeMemberLayout
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.TraceAnyLift
/-! # The admission of a member read after a replayed continuation

A member of the composed family is the continuation replayed on its realization,
followed by a member of the smaller family. Both parts are admitted. Every input
which the member of the smaller family adds to its own old chart has a twin added
by the realization of the composed start and kept by the replay: an input which
the realization of the smaller start adds lies at the place of an input which the
realization of the composed start adds, and an input which the smaller block's
start adds is traced through the continuation from an input which the composed
start adds, and then, raised, through its replay. So every promotion of the
smaller member consumes an input which the composed member added, and the
composed member is admitted.
Source: `05-elimination.tex:100–118,233–269,598–605,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem heq_free_val {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d) (h : HEq f g)
    (hac : a = c) (hbd : b = d) (x : Fin a) : (f x).val = (g (Fin.cast hac x)).val := by
  subst hac
  subst hbd
  cases eq_of_heq h
  rfl

/-- An input which a passive comparison adds is kept by changes which keep its
added inputs. -/
theorem Retention.added_preserved {J J₁ : Endpoint source} {p : Retention J J₁} (pass : p.Passive)
    {M : ℕ} {cs : List (Change M J₁.k)} (keeps : ∀ c ∈ cs, c.KeepsAdded (J₁.n - J.n) p.free)
    (l : Fin (J₁.n + J₁.k)) (hl : l ∉ range p.position) :
    Change.preserves cs (InputPlace.ofIndex l) (InputPlace.ofIndex l) := by
  obtain ⟨ord, fr⟩ := Change.preserves_of_keepsAdded keeps
  induction l using Fin.addCases with
  | left x =>
    have small : x.val < J₁.n - J.n :=
      (pass.ordinary_not_range x).mp ((Retention.position_ordinary_not_range x).mp hl)
    rw [InputPlace.ofIndex_left]
    exact ord x.val small
  | right f =>
    have notFree : f ∉ range p.free := (Retention.position_free_not_range f).mp hl
    rw [InputPlace.ofIndex_right]
    exact fr f.val (fun i h => notFree ⟨i, Fin.ext h⟩)

/-- The continuation replayed on a realization, followed by a member of the
smaller family from the end of that replay, is admitted. -/
theorem Segment.composite_member_valid {X J I' J₁ K D₀ V E : Endpoint source}
    (R₂ : Segment X J I') (G : Segment X J₁ K) (BD : Segment D₀ I' V) (C' : Segment D₀ K E)
    {p : Retention J J₁} {out : Retention I' K} (same : out.sameInsertion p) (passOut : out.Passive)
    (ret : G.retention = R₂.retention.compose p)
    (raised : List.Forall₂ (RaisedReplay source (J₁.n - J.n) (J₁.d - J.d) p.free) R₂.changes G.changes)
    (keeps : ∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free)
    (added : ∀ i ∉ range BD.retention.position, ∃ l ∉ range R₂.retention.position,
      Change.preserves R₂.changes (InputPlace.ofIndex l) (InputPlace.ofIndex i))
    (position : ∀ y, C'.retention.position y = out.position (BD.retention.position y))
    (active : 0 < G.shape.length)
    (validG : ∀ j c, G.changes[j]? = some c → G.validChange j c)
    (validC : ∀ j c, C'.changes[j]? = some c → C'.validChange j c) :
    ∀ j c, (G.extend C'.suffix).changes[j]? = some c → (G.extend C'.suffix).validChange j c := by
  have pass : p.Passive := same.2.2.1
  have count : K.n - I'.n = J₁.n - J.n := same.2.2.2.symm
  have hk : K.k = J₁.k := G.sameFree.symm
  have hk₀ : I'.k = J.k := R₂.sameFree.symm
  have positions : ∀ i, (p.ordinary i).val = (J₁.n - J.n) + i.val := pass.1
  have whole : G.changes.take R₂.changes.length = G.changes := by
    rw [raised.length_eq]
    exact List.take_of_length_le (le_refl _)
  apply Segment.extend_valid_retested G C' active validG validC
  intro j hj
  by_cases hout : j ∈ range out.position
  · obtain ⟨i, rfl⟩ := hout
    have notB : i ∉ range BD.retention.position := by
      rintro ⟨y, rfl⟩
      exact hj ⟨y, position y⟩
    obtain ⟨l₀, fresh, trace⟩ := added i notB
    induction i using Fin.addCases with
    | left o =>
      rw [InputPlace.ofIndex_left] at trace
      obtain ⟨l, hl, tr⟩ := Segment.lifted_bounded_origin_raised R₂ G p ret positions raised
        R₂.changes.length o.val ⟨l₀, fresh, by rw [List.take_of_length_le (le_refl _)]; exact trace⟩
      refine ⟨l, hl, ?_⟩
      rw [whole] at tr
      have place : InputPlace.ofIndex (out.position (Fin.castAdd I'.k o)) =
          .ordinary ((J₁.n - J.n) + o.val) := by
        simp only [Retention.position, Fin.addCases_left, InputPlace.ofIndex_left]
        rw [passOut.1 o, count]
      rw [place]
      exact tr
    | right f =>
      rw [InputPlace.ofIndex_right] at trace
      obtain ⟨l, hl, tr⟩ := Segment.lifted_free_origin_raised R₂ G p ret raised
        R₂.changes.length (Fin.cast hk₀ f) ⟨l₀, fresh, by rw [List.take_of_length_le (le_refl _)]; exact trace⟩
      refine ⟨l, hl, ?_⟩
      rw [whole] at tr
      have place : InputPlace.ofIndex (out.position (Fin.natAdd I'.n f)) =
          .free (p.free (Fin.cast hk₀ f)).val := by
        simp only [Retention.position, Fin.addCases_right, InputPlace.ofIndex_right]
        rw [heq_free_val out.free p.free same.2.1.symm hk₀ hk f]
      rw [place]
      exact tr
  · obtain ⟨l, hl, eq⟩ := Retention.same_added_place passOut pass count hk hk₀ same.2.1.symm j hout
    refine ⟨l, ?_, ?_⟩
    · rw [ret]
      exact Retention.not_mem_range_compose_position hl
    · rw [← eq]
      exact Retention.added_preserved pass keeps l hl

#print axioms Retention.added_preserved
#print axioms Segment.composite_member_valid

end Hilbert16.CleanRoom
