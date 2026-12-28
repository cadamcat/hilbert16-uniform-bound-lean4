import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Words
/-! # Projection facts for tests and evaluations of a passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}

/-- The jets of the pullback of an evaluated old function: the old jets along
lifted words, zero along words with a passive slot. -/
def passiveLiftedJet (n q k : ℕ) (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (w : List (ComplexDerivativeSlot ((n + q) + k))) (z : ℂ) : ℂ :=
  match passiveUnliftWord n q k w with
  | some v => J v z
  | none => 0

/-- Projection facts for ordinary tests, inputs and lifted evaluations. -/
def PassivePushFacts (n q k : ℕ) : Prop :=
  (∀ (b : Space n) (r : Space q) (N : ℕ) (O : OrdinaryTest (n + q) (Fin.append b r) N),
    AnalyticOnNhd ℂ (fun z => passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value z)) O.domain ∧
    (∀ z, z ∈ O.domain → star z ∈ O.domain →
      passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value (star z)) =
        fun j => star (passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value z) j)) ∧
    (∀ u : ℝ, (u : ℂ) ∈ O.domain →
      passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value u) =
        fun j => (passiveOrdinaryProjection (𝕜 := ℝ) n q (O.real_reference u) j : ℂ)) ∧
    Tendsto (fun u : ℝ => passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value u)) atTop
      (𝓝 (fun j => (b j : ℂ)))) ∧
  (∀ (b : Space n) (r : Space q) (W : Set (Space n)), IsOpen W → b ∈ W →
    IsOpen (passiveOrdinaryProjection (𝕜 := ℝ) n q ⁻¹' W) ∧
      Fin.append b r ∈ passiveOrdinaryProjection (𝕜 := ℝ) n q ⁻¹' W) ∧
  (∀ (v : ComplexSpace (n + q)) (f : ComplexSpace k),
    passiveInputProjection (𝕜 := ℂ) n q k (Fin.append v f) =
      Fin.append (passiveOrdinaryProjection (𝕜 := ℂ) n q v) f) ∧
  (∀ {Tag : Type} (g : LiftedFunction Tag (n + k)) (D : Set ℂ)
      (input : ℂ → ComplexSpace (n + k)) (input' : ℂ → ComplexSpace ((n + q) + k)),
    (∀ z, passiveInputProjection (𝕜 := ℂ) n q k (input' z) = input z) →
    ∀ V : LiftedEvaluation (passivePull n q k g) D input', ∀ z ∈ D,
      ∃ (W : Set ℂ) (rep : g.Representative), IsOpen W ∧ z ∈ W ∧ g.tag rep = V.lift ∧
        ∀ w ∈ W ∩ D, input w ∈ g.domain rep ∧ ∀ word,
          V.jet (passiveLiftWord n q k word) w = complexIndependentJet word (g.value rep) (input w)) ∧
  (∀ {Tag : Type} (g : LiftedFunction Tag (n + k)) (D : Set ℂ)
      (input : ℂ → ComplexSpace (n + k)) (input' : ℂ → ComplexSpace ((n + q) + k)),
    (∀ z, passiveInputProjection (𝕜 := ℂ) n q k (input' z) = input z) →
    ∀ V : LiftedEvaluation g D input, ∀ z ∈ D,
      ∃ (W : Set ℂ) (rep : (passivePull n q k g).Representative), IsOpen W ∧ z ∈ W ∧
        (passivePull n q k g).tag rep = V.lift ∧
        ∀ w ∈ W ∩ D, input' w ∈ (passivePull n q k g).domain rep ∧ ∀ word,
          passiveLiftedJet n q k V.jet word w =
            complexIndependentJet word ((passivePull n q k g).value rep) (input' w)) ∧
  (∀ (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ) (z : ℂ),
    passiveLiftedJet n q k J [] z = J [] z) ∧
  (∀ (J J' : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ) (z : ℂ),
    (∀ v, J v z = J' v z) → ∀ w, passiveLiftedJet n q k J w z = passiveLiftedJet n q k J' w z) ∧
  ∀ (v : ComplexSpace n) (p : ComplexSpace q) (f : ComplexSpace k),
    passiveInputProjection (𝕜 := ℂ) n q k (Fin.append (Fin.append v p) f) = Fin.append v f

end Hilbert16.OrdinaryPacketPackages
