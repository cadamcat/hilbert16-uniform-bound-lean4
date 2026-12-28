import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The layout of a member read after a replayed prefix

A member of the composed family is a prefix from the realization to a
realization of the smaller block's start, followed by a member of the smaller
family. Its layout keeps the final coordinate order of the smaller member,
read through a bijection of the independent coordinates of the composed chart
with those of the smaller chart. That bijection carries the old free inputs to
the old free inputs of the smaller chart and the exogenous inputs to the
exogenous inputs. The exogenous inputs of the composed member are those of the
realization; the prefix carries each of them to the matching exogenous input of
the smaller member. Free records are read by position, and the bounded outputs
of the ordinary records are given.
Source: `05-elimination.tex:84–98,334–381,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The exogenous block between the ordinary and the free block, taken out. -/
def insertMiddle (a e b : ℕ) : Fin ((a + e) + b) ≃ Fin (a + b) ⊕ Fin e :=
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <| (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans <|
      (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))

theorem insertMiddle_ordinary (a e b : ℕ) (i : Fin a) :
    insertMiddle a e b (Fin.castAdd b (Fin.castAdd e i)) = Sum.inl (Fin.castAdd b i) := by
  simp [insertMiddle]

theorem insertMiddle_exogenous (a e b : ℕ) (i : Fin e) :
    insertMiddle a e b (Fin.castAdd b (Fin.natAdd a i)) = Sum.inr i := by
  simp [insertMiddle]

theorem insertMiddle_free (a e b : ℕ) (j : Fin b) :
    insertMiddle a e b (Fin.natAdd (a + e) j) = Sum.inl (Fin.natAdd a j) := by
  simp [insertMiddle]

/-- A bijection of the independent coordinates, with an exogenous block
inserted between the ordinary and the free block on both sides. -/
def insertBijection {a b a' b' : ℕ} (e : ℕ) (P : Fin (a + b) ≃ Fin (a' + b')) :
    Fin ((a + e) + b) ≃ Fin ((a' + e) + b') :=
  (insertMiddle a e b).trans ((Equiv.sumCongr P (Equiv.refl _)).trans (insertMiddle a' e b').symm)

theorem insertBijection_free {a b a' b' : ℕ} (e : ℕ) (P : Fin (a + b) ≃ Fin (a' + b')) (j : Fin b) (j' : Fin b')
    (h : P (Fin.natAdd a j) = Fin.natAdd a' j') :
    insertBijection e P (Fin.natAdd (a + e) j) = Fin.natAdd (a' + e) j' := by
  rw [insertBijection, Equiv.trans_apply, Equiv.trans_apply, insertMiddle_free, Equiv.sumCongr_apply,
    Sum.map_inl, h, Equiv.symm_apply_eq, insertMiddle_free]

theorem insertBijection_exogenous {a b a' b' : ℕ} (e : ℕ) (P : Fin (a + b) ≃ Fin (a' + b')) (i : Fin e) :
    insertBijection e P (Fin.castAdd b (Fin.natAdd a i)) = Fin.castAdd b' (Fin.natAdd a' i) := by
  rw [insertBijection, Equiv.trans_apply, Equiv.trans_apply, insertMiddle_exogenous, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.refl_apply, Equiv.symm_apply_eq, insertMiddle_exogenous]

theorem insertBijection_ordinary {a b a' b' : ℕ} (e : ℕ) (P : Fin (a + b) ≃ Fin (a' + b')) (i : Fin a) :
    insertBijection e P (Fin.castAdd b (Fin.castAdd e i)) =
      (insertMiddle a' e b').symm (Sum.inl (P (Fin.castAdd b i))) := by
  rw [insertBijection, Equiv.trans_apply, Equiv.trans_apply, insertMiddle_ordinary, Equiv.sumCongr_apply,
    Sum.map_inl]

#print axioms insertMiddle_ordinary
#print axioms insertMiddle_exogenous
#print axioms insertMiddle_free
#print axioms insertBijection_free
#print axioms insertBijection_exogenous
#print axioms insertBijection_ordinary

namespace Layout

variable {X J₁ K D₀ E : Endpoint source} {Pre : Segment X J₁ K} {C' : Segment D₀ K E} {e r r' : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The layout of a replayed prefix followed by a member of the smaller
family, in the final coordinate order of that member. -/
def prependMember (L' : Layout C' e r')
    (σ : Fin ((X.n + e) + X.k) ≃ Fin ((D₀.n + e) + D₀.k)) (φ : Fin X.k → Fin D₀.k)
    (σFree : ∀ j, σ (Fin.natAdd (X.n + e) j) = Fin.natAdd (D₀.n + e) (φ j))
    (σExo : ∀ i, σ (Fin.castAdd X.k (Fin.natAdd X.n i)) = Fin.castAdd D₀.k (Fin.natAdd D₀.n i))
    (oldFree : ∀ j, (Pre.extend C'.suffix).oldFree j = C'.oldFree (φ j))
    (records : Fin r ↪ Fin (J₁.n + J₁.k)) (exogenous : Fin e ↪ Fin (J₁.n + J₁.k))
    (added : ∀ l, l ∈ range records ∨ l ∈ range exogenous ↔ l ∉ range Pre.retention.position)
    (disjoint : Disjoint (range records) (range exogenous))
    (path : ∀ i, Change.preserves Pre.changes (InputPlace.ofIndex (exogenous i))
      (InputPlace.ofIndex (L'.exogenous i)))
    (bounded : ∀ i j, records i = Fin.castAdd J₁.k j → (Pre.extend C'.suffix).boundedOutput (records i)) :
    Layout (Pre.extend C'.suffix) e r where
  perm := σ.trans L'.perm
  old := by
    intro j
    show L'.perm (σ (Fin.natAdd (X.n + e) j)) = _
    rw [σFree, L'.old, oldFree]
  records := records
  exogenous := exogenous
  added := added
  disjoint := disjoint
  passive := by
    intro i
    rw [Segment.extend_changes]
    show Change.preserves (Pre.changes ++ C'.suffix.changes.map (Change.cast Pre.sameFlag.symm Pre.sameFree.symm))
      (InputPlace.ofIndex (exogenous i)) (InputPlace.ofIndex (L'.perm (σ (Fin.castAdd X.k (Fin.natAdd X.n i)))))
    rw [σExo]
    exact Change.preserves_append _ _ (path i) ((Change.preserves_cast _ _ _ _ _).mpr (L'.passive i))
  free_records := by
    intro j q eq x _
    rw [eq]
    exact (Pre.extend C'.suffix).earlier.read_free (Pre.extend C'.suffix).sameFree x q
  bounded_records := bounded

section

variable (L' : Layout C' e r')
    (σ : Fin ((X.n + e) + X.k) ≃ Fin ((D₀.n + e) + D₀.k)) (φ : Fin X.k → Fin D₀.k)
    (σFree : ∀ j, σ (Fin.natAdd (X.n + e) j) = Fin.natAdd (D₀.n + e) (φ j))
    (σExo : ∀ i, σ (Fin.castAdd X.k (Fin.natAdd X.n i)) = Fin.castAdd D₀.k (Fin.natAdd D₀.n i))
    (oldFree : ∀ j, (Pre.extend C'.suffix).oldFree j = C'.oldFree (φ j))
    (records : Fin r ↪ Fin (J₁.n + J₁.k)) (exogenous : Fin e ↪ Fin (J₁.n + J₁.k))
    (added : ∀ l, l ∈ range records ∨ l ∈ range exogenous ↔ l ∉ range Pre.retention.position)
    (disjoint : Disjoint (range records) (range exogenous))
    (path : ∀ i, Change.preserves Pre.changes (InputPlace.ofIndex (exogenous i))
      (InputPlace.ofIndex (L'.exogenous i)))
    (bounded : ∀ i j, records i = Fin.castAdd J₁.k j → (Pre.extend C'.suffix).boundedOutput (records i))

theorem prependMember_records :
    (L'.prependMember σ φ σFree σExo oldFree records exogenous added disjoint path bounded).records = records :=
  rfl

theorem prependMember_exogenous :
    (L'.prependMember σ φ σFree σExo oldFree records exogenous added disjoint path bounded).exogenous =
      exogenous :=
  rfl

theorem prependMember_perm :
    (L'.prependMember σ φ σFree σExo oldFree records exogenous added disjoint path bounded).perm =
      σ.trans L'.perm :=
  rfl

/-- The composed member assembles its points as the smaller member does, after
the bijection of the independent coordinates, when the old free inputs of the
smaller chart at its hit are the ones placed there. -/
theorem prependMember_assemble (a : ℕ) (z : Space (X.n + e))
    (z' : Space (D₀.n + e))
    (place : ∀ i : Fin ((D₀.n + e) + D₀.k),
      Fin.append z (X.field.freeInput (X.anchors.point ((Pre.extend C'.suffix).index a))) (σ.symm i) =
        Fin.append z' (D₀.field.freeInput (D₀.anchors.point (C'.index a))) i) :
    (L'.prependMember σ φ σFree σExo oldFree records exogenous added disjoint path bounded).assemble a z =
      L'.assemble a z' := by
  funext i
  show Fin.append z (X.field.freeInput (X.anchors.point ((Pre.extend C'.suffix).index a)))
      ((σ.trans L'.perm).symm i) = Fin.append z' (D₀.field.freeInput (D₀.anchors.point (C'.index a))) (L'.perm.symm i)
  rw [Equiv.symm_trans_apply]
  exact place _

end

#print axioms prependMember
#print axioms prependMember_records
#print axioms prependMember_exogenous
#print axioms prependMember_perm
#print axioms prependMember_assemble

end Layout

end Hilbert16.CleanRoom
