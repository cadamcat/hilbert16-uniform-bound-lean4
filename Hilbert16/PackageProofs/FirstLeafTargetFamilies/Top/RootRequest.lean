import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
/-!
# The first-band finite request

The root request adds the root labels, required derivatives and common
numerical controls while retaining the original ordinary room and joins.
Source: 03-separation.tex:91–112,1211–1224,1288–1299.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The first-band request of the coupling with coefficients `ell` over the seed request `R`.
Source: 03-separation.tex:91–112,1211–1224. -/
def leafRootRequest (F : FlagSignature m k) (R : PacketRequest m n k b) (ell : Space m) :
    PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ Hilbert16.RootTargets.rootLabels m
    derivatives := R.derivatives ∪ Hilbert16.RootTargets.rootDerivativeWords (n + k)
    derivatives_sublist := R.derivatives_sublist.union
      (Hilbert16.RootTargets.rootDerivativeWords_sublistClosed (n + k))
    minimumSideWeight := max R.minimumSideWeight
      (max (Hilbert16.RootTargets.leadingSideWeight F) (2 + ∑ j : Fin m, |ell j|))
    minimumSideWeight_positive :=
      lt_of_lt_of_le R.minimumSideWeight_positive (le_max_left _ _)
    jetOrder := max R.jetOrder 2
    collarWindowConstant := max R.collarWindowConstant 2
    collarWindowConstant_positive := lt_max_of_lt_right two_pos }

theorem leafRootRequest_ordinary (F : FlagSignature m k) (R : PacketRequest m n k b)
    (ell : Space m) : (leafRootRequest F R ell).ordinary = R.ordinary := rfl

theorem leafRootRequest_joins (F : FlagSignature m k) (R : PacketRequest m n k b)
    (ell : Space m) : (leafRootRequest F R ell).retainedJoins = R.retainedJoins := rfl

/-- The first-band request extends the seed request (the proof of `exists_first_leaf_root`).
Source: 03-separation.tex:91–112,1211–1224. -/
theorem leafRootRequest_extension (F : FlagSignature m k) (R : PacketRequest m n k b)
    (ell : Space m) : LaterRequestExtension R (leafRootRequest F R ell) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ht _ => ht⟩
  · refine ⟨fun _ hx => Finset.mem_union_left _ hx, fun _ hx => hx,
      fun _ hx => Finset.mem_union_left _ hx,
      fun _ hx => hx, le_max_left _ _, fun _ => le_rfl, fun _ hx => hx,
      fun _ hx => hx, le_max_left _ _, le_rfl, le_rfl, fun _ hx => hx, fun _ hx => hx,
      fun _ hx => hx⟩
  · intro j hj
    exact le_rfl
  · intro p hp
    exact hp
  · exact le_rfl
  · exact le_max_left _ _
  · intro r hr hnew j hj l hlj
    exact False.elim (hnew hr)

/-- The first-band request adds only the root labels, which are not terminal (`C.firstBand`
gives `0 < m`), and no domain uses and no transitions, so every ordinary room in the item domains
of the root labels fits it.
Source: 03-separation.tex:91–112,1146–1162,1211–1224; 04-calculus.tex:280–313. -/
theorem leafRootRequest_roomFits (R : PacketRequest m n k b) (ell : Space m)
    (hitems : ∀ U, PacketRequest.NewItemDomain C R (leafRootRequest F R ell) U →
      closure R.ordinary.larger ⊆ U) :
    OrdinaryRoomFits C R (leafRootRequest F R ell) := by
  refine ⟨?_, fun U hU hnot => absurd hU hnot, hitems⟩
  rintro sign α h (⟨hl, hold⟩ | ⟨u, hu, hnew, -⟩ | ⟨t, ht, hnew, -⟩)
  · rcases Finset.mem_union.1 hl with hl | hl
    · exact (hold hl).elim
    · have hα : α = PacketLabel.root m := by
        classical
        simp only [Hilbert16.RootTargets.rootLabels, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq] at hl
        rcases hl with ⟨-, hl⟩ | ⟨-, hl⟩ <;> exact hl
      subst hα
      have hm := congrArg Fin.val h
      simp [PacketLabel.root] at hm
      exact absurd hm (Nat.pos_iff_ne_zero.1 C.firstBand.pos).symm
  · exact (hnew hu).elim
  · exact (hnew ht).elim

/-- The root enlargement adds only domains from the fixed finite list.
Source: 03-separation.tex:91–98,1211–1224. -/
theorem leafRootRequest_item_mem (R : PacketRequest m n k b) (ell : Space m)
    {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C R (leafRootRequest F R ell) U) :
    U ∈ firstLeafItemDomains C ell := by
  unfold PacketRequest.NewItemDomain at h
  rcases h with ⟨t, ht, hnew, _⟩ | ⟨x, hx, hnew, hU⟩ | ⟨u, hu, hnew, _⟩
  · exact absurd ht hnew
  · simp only [leafRootRequest, Finset.mem_union] at hx
    rcases hx with h | h
    · exact absurd h hnew
    · exact root_label_item_mem C ell h hU
  · exact absurd hu hnew

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
