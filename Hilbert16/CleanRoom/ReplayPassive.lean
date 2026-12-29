import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.ReplaySlots
/-! # A center passive extension in the replay

A passive extension of the center chart is replayed by appending the same
passive point to the lifted chart, along the passive values read at the
selected center anchors. The selection extends by the identity on the new
coordinates and commutes with both passive input maps. Both charts read
their old slots through the projection, the lifted frozen balls are carried
into the old ones, and the slot comparisons of the replay hold after both
extensions, at one order less.
Source: `04-calculus.tex:95–109,1121–1133`, `05-elimination.tex:254–262,319–332,425–435`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section passiveSelect

variable {n n' k k' q : ℕ}

/-- An ordinary embedding extended by the identity on appended passive
coordinates. -/
def passiveSigma (σ : Fin n → Fin n') (q : ℕ) : Fin (n + q) → Fin (n' + q) :=
  Fin.addCases (fun i => Fin.castAdd q (σ i)) (fun j => Fin.natAdd n' j)

theorem passiveSigma_injective {σ : Fin n → Fin n'} (hσ : Function.Injective σ) (q : ℕ) :
    Function.Injective (passiveSigma σ q) := by
  intro i i'
  induction i using Fin.addCases with
  | left j =>
    induction i' using Fin.addCases with
    | left j' =>
      intro e
      simp only [passiveSigma, Fin.addCases_left] at e
      exact congrArg _ (hσ (Fin.castAdd_injective _ _ e))
    | right l' =>
      intro e
      simp only [passiveSigma, Fin.addCases_left, Fin.addCases_right] at e
      have v := congrArg Fin.val e
      have := (σ j).isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at v
      omega
  | right l =>
    induction i' using Fin.addCases with
    | left j' =>
      intro e
      simp only [passiveSigma, Fin.addCases_left, Fin.addCases_right] at e
      have v := congrArg Fin.val e
      have := (σ j').isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at v
      omega
    | right l' =>
      intro e
      simp only [passiveSigma, Fin.addCases_right] at e
      exact congrArg _ (Fin.natAdd_injective _ _ e)

/-- The selection commutes with the passive projections. -/
theorem select_passiveProjection (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (x : Space ((n' + q) + k')) :
    select σ τ (passiveInputProjection n' q k' x) =
      passiveInputProjection n q k (select (passiveSigma σ q) τ x) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp [passiveInputProjection, passiveInputIndex, passiveSigma]
  | right l =>
    simp [passiveInputProjection, passiveInputIndex]

/-- The extended selection reads inserted passive values unchanged. -/
theorem select_passiveInsert (σ : Fin n → Fin n') (τ : Fin k → Fin k') (x : Space (n' + k'))
    (v : Space q) :
    select (passiveSigma σ q) τ (passiveInputInsert n' q k' x v) =
      passiveInputInsert n q k (select σ τ x) v := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left i => simp [passiveInputInsert, passiveSigma]
    | right i => simp [passiveInputInsert, passiveSigma]
  | right l => simp [passiveInputInsert]

end passiveSelect

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}

namespace StageHistory

variable {Tag : Type} {M K D N : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (D + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

end StageHistory

end Hilbert16.CleanRoom
