import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.UniformFamilies
/-!
# The request of the first-band coupling of a first paired leaf

The request of `exists_first_leaf_root` (Pending/FirstLeafRoot.lean) as a function of the seed
request: both root raw labels, the empty and first-order derivative words, a side weight above
every leading pair and above `2 + ∑ |ell j|`, and jet order at least two. It is a later request
extension of the seed and keeps its ordinary room and joins.
Source: 03-separation.tex:91–112,1211–1224,1288–1299.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The first-band request of the coupling with coefficients `ell` over the seed request `R`.
Source: 03-separation.tex:91–112,1211–1224. -/
def firstLeafRootRequest (F : FlagSignature m k) (R : PacketRequest m n k b) (ell : Space m) :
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

theorem firstLeafRootRequest_ordinary (F : FlagSignature m k) (R : PacketRequest m n k b)
    (ell : Space m) : (firstLeafRootRequest F R ell).ordinary = R.ordinary := rfl

theorem firstLeafRootRequest_joins (F : FlagSignature m k) (R : PacketRequest m n k b)
    (ell : Space m) : (firstLeafRootRequest F R ell).retainedJoins = R.retainedJoins := rfl

/-- The first-band request extends the seed request (the proof of `exists_first_leaf_root`).
Source: 03-separation.tex:91–112,1211–1224. -/
theorem firstLeafRootRequest_extension (F : FlagSignature m k) (R : PacketRequest m n k b)
    (ell : Space m) : LaterRequestExtension R (firstLeafRootRequest F R ell) := by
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
theorem firstLeafRootRequest_roomFits (R : PacketRequest m n k b) (ell : Space m)
    (hitems : ∀ U, PacketRequest.NewItemDomain C R (firstLeafRootRequest F R ell) U →
      closure R.ordinary.larger ⊆ U) :
    OrdinaryRoomFits C R (firstLeafRootRequest F R ell) := by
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

/-- The first-band request adds no background uses or transitions. -/
theorem firstLeafRootRequest_backgroundFits (R : PacketRequest m n k b) (ell : Space m) :
    BackgroundRoomFits C R (firstLeafRootRequest F R ell) := by
  intro l sign label last added
  rcases added with ⟨t, ht, fresh, _⟩ | ⟨u, hu, fresh, _⟩ |
    ⟨t, ht, fresh, _⟩ | ⟨t, ht, active, _⟩
  · exact (fresh ht).elim
  · exact (fresh hu).elim
  · exact (fresh ht).elim
  · obtain ⟨_, u, hu, fresh, _⟩ := active
    exact (fresh hu).elim

end Hilbert16.Separation
