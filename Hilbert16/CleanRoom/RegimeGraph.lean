import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Calculus.RateFamily
/-! # Selecting the independent inputs of the solved chart -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T S : Type} {m k n l : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {C : PacketCore T F n b}

/-- Only a tail need enter the room of the graph or the ordinary
substitution. The old independent free values suffice to select
a regime there. Source: `04-calculus.tex:223–241,675–687,943–953`. -/
theorem regimeAt_of_free_tail (A : PacketRegimeWitness C) (D : PacketCore S F l c)
    (x : ℕ → Space (l + k)) (inside : ∀ᶠ a in atTop, x a ∈ D.realDomain)
    (ord : Tendsto (fun a i => x a (Fin.castAdd k i)) atTop (𝓝 c))
    (free : ∀ a i, x a (Fin.natAdd l i) = A.point a (Fin.natAdd n i)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D (x ∘ s) := by
  obtain ⟨N,tail⟩ := eventually_atTop.mp inside
  let shift := fun a => a + N
  have grow : StrictMono shift := fun _ _ hab => Nat.add_lt_add_right hab _
  obtain ⟨s,strict,reg⟩ := regimeAt_of_free (reindex A shift grow) D (x ∘ shift)
    (fun a => tail _ (Nat.le_add_left _ _)) (ord.comp grow.tendsto_atTop)
    (fun a => free (shift a))
  exact ⟨shift ∘ s,grow.comp strict,reg⟩

variable {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {y : Space N} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append y u)}
  {B : PacketRegimeWitness (Y 0).core}

end Hilbert16.CleanRoom
