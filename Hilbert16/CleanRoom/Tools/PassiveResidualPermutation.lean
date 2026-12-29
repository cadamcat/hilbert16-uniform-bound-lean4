import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Segment
/-! # Independent positions after adjoining one passive residual -/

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

variable (L : Layout C 0 r) (p : Retention E U) (ξ : Fin (U.n + U.k))
  (fresh : ξ ∉ range p.position) (size : U.n + U.k = E.n + E.k + 1)

end Layout
end Hilbert16.CleanRoom
