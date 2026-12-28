import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Independent positions after adjoining one passive residual -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U : Endpoint source}
  {C : Segment X I E}

namespace Retention

variable (p : Retention E U) (ξ : Fin (U.n + U.k))

/-- The extra position is outside every retained input, and the
single extra count makes these positions exhaustive. -/
def oneExtraOrder (fresh : ξ ∉ range p.position) (size : U.n + U.k = E.n + E.k + 1) :
    Fin (E.n + E.k) ⊕ Fin 1 ≃ Fin (U.n + U.k) := by
  let f : Fin (E.n + E.k) ⊕ Fin 1 → Fin (U.n + U.k) := Sum.elim p.position (fun _ => ξ)
  have injective : Function.Injective f := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (p.position_injective h)
      | inr j => exact (fresh ⟨i, h⟩).elim
    | inr i =>
      cases y with
      | inl j => exact (fresh ⟨j, h.symm⟩).elim
      | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨injective, by simpa only [Fintype.card_sum, Fintype.card_fin] using size.symm⟩)

@[simp] theorem oneExtraOrder_old (fresh : ξ ∉ range p.position)
    (size : U.n + U.k = E.n + E.k + 1) (j : Fin (E.n + E.k)) :
    p.oneExtraOrder ξ fresh size (Sum.inl j) = p.position j := rfl

@[simp] theorem oneExtraOrder_new (fresh : ξ ∉ range p.position)
    (size : U.n + U.k = E.n + E.k + 1) (j : Fin 1) :
    p.oneExtraOrder ξ fresh size (Sum.inr j) = ξ := rfl

end Retention

namespace Layout

private def extraLast (a f : ℕ) : Fin ((a + 1) + f) ≃ Fin (a + f) ⊕ Fin 1 :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
          ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))))

private theorem extraLast_ordinary {a f : ℕ} (j : Fin a) :
    extraLast a f (Fin.castAdd f (Fin.castAdd 1 j)) = Sum.inl (Fin.castAdd f j) := by
  simp [extraLast]

private theorem extraLast_free {a f : ℕ} (j : Fin f) :
    extraLast a f (Fin.natAdd (a + 1) j) = Sum.inl (Fin.natAdd a j) := by
  simp [extraLast]

private theorem extraLast_extra {a f : ℕ} (j : Fin 1) :
    extraLast a f (Fin.castAdd f (Fin.natAdd a j)) = Sum.inr j := by
  simp [extraLast]

variable (L : Layout C 0 r) (p : Retention E U) (ξ : Fin (U.n + U.k))
  (fresh : ξ ∉ range p.position) (size : U.n + U.k = E.n + E.k + 1)

/-- The passive residual is the last ordinary parameter of the
layout, while each previous input retains its actual position.
Source: `05-elimination.tex:84–98,233–249,818–845`. -/
def addPassivePermutation : Fin ((X.n + 1) + X.k) ≃ Fin (U.n + U.k) :=
  (extraLast X.n X.k).trans
    ((Equiv.sumCongr L.perm (Equiv.refl _)).trans (p.oneExtraOrder ξ fresh size))

theorem addPassivePermutation_ordinary (j : Fin X.n) :
    L.addPassivePermutation p ξ fresh size (Fin.castAdd X.k (Fin.castAdd 1 j)) =
      p.position (L.perm (Fin.castAdd X.k j)) := by
  simp [addPassivePermutation, extraLast_ordinary]

theorem addPassivePermutation_free (j : Fin X.k) :
    L.addPassivePermutation p ξ fresh size (Fin.natAdd (X.n + 1) j) =
      p.position (L.perm (Fin.natAdd X.n j)) := by
  simp [addPassivePermutation, extraLast_free]

theorem addPassivePermutation_extra (j : Fin 1) :
    L.addPassivePermutation p ξ fresh size (Fin.castAdd X.k (Fin.natAdd X.n j)) = ξ := by
  simp [addPassivePermutation, extraLast_extra]

#print axioms addPassivePermutation_ordinary
#print axioms addPassivePermutation_free
#print axioms addPassivePermutation_extra

end Layout
end Hilbert16.CleanRoom
