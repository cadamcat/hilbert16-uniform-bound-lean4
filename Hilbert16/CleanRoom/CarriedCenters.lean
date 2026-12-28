import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TransverseFixed
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse coordinate at the carried centers

The coordinate map of a thickness change keeps the lower and free inputs,
and on its room the old transverse coordinate is the stored width to the
power times the new passive coordinate. When the new anchors take the lower
and free inputs of the old anchors and the passive value `u`, and the
transverse coordinate of their images tends to zero, that coordinate is at
most `2 |u|` times the width at the transverse center to the power. No
calibration of the old anchors is used.
Source: `05-elimination.tex:233–262,283–302,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- At the images of the new anchors, the old transverse coordinate is at
most `2 |u|` times the `power`-th power of the width at its transverse
center. -/
theorem carried_transverse (calculus : Packages.FormulaPacketClosure source)
    (v : StageWidth H.endpoint) (hv : v.Regular H.endpoint) (power : ℕ) (u : ℝ)
    (Φ : Space ((n + 1) + K) → Space ((n + 1) + K)) (U : Set (Space ((n + 1) + K)))
    (a' : ℕ → Space ((n + 1) + K)) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (lower : ∀ x (j : Fin n),
      Φ x (Fin.castAdd K (Fin.castAdd 1 j)) = x (Fin.castAdd K (Fin.castAdd 1 j)))
    (free : ∀ x (i : Fin K), Φ x (Fin.natAdd (n + 1) i) = x (Fin.natAdd (n + 1) i))
    (transverse : ∀ x ∈ U, Φ x (Fin.castAdd K (Fin.last n)) =
      H.value v.formula (Φ x) ^ power * x (Fin.castAdd K (Fin.last n)))
    (inside : ∀ a, a' a ∈ U)
    (anchors : ∀ᶠ a in atTop,
      (∀ j : Fin n, a' a (Fin.castAdd K (Fin.castAdd 1 j)) =
        B.point (σ a) (Fin.castAdd K (Fin.castAdd 1 j))) ∧
      (∀ i : Fin K, a' a (Fin.natAdd (n + 1) i) = B.point (σ a) (Fin.natAdd (n + 1) i)) ∧
      a' a (Fin.castAdd K (Fin.last n)) = u)
    (vanish : Tendsto (fun a => Φ (a' a) (Fin.castAdd K (Fin.last n))) atTop (𝓝 0)) :
    ∀ᶠ a in atTop, |Φ (a' a) (Fin.castAdd K (Fin.last n))| ≤
      2 * |u| * |H.value v.formula
        (transverseCenter (Fin.castAdd K (Fin.last n)) (Φ (a' a)))| ^ power := by
  obtain ⟨ok, -, -⟩ := (calculus.1 H.endpoint).1 v.formula hv.admissible
  have coeff := hv.strict_coefficients (Option.some_get ok).symm
  have pos : ((H.packet v.formula).get ok).Positive := fun sign μ lt => coeff sign μ lt.le
  have strict : ∀ sign ν,
      (((H.packet v.formula).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν :=
    fun sign ν ne => not_le.mp fun le => ne (coeff sign ν le)
  have center : (Fin.append b (0 : Space 1) : Space (n + 1)) (Fin.last n) = 0 := by
    rw [show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right]
    rfl
  have conv : ∀ j : Fin (n + 1), Tendsto (fun a => Φ (a' a) (Fin.castAdd K j)) atTop
      (𝓝 ((Fin.append b (0 : Space 1) : Space (n + 1)) j)) := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [center]
      exact vanish
    | cast j =>
      have lim := (tendsto_pi_nhds.mp (B.ordinary_converges.comp hσ)) (Fin.castSucc j)
      refine lim.congr' ?_
      filter_upwards [anchors] with a ha
      show B.point (σ a) (Fin.castAdd K (Fin.castAdd 1 j)) =
        Φ (a' a) (Fin.castAdd K (Fin.castAdd 1 j))
      rw [lower, ha.1 j]
  have freeq : ∀ᶠ a in atTop, ∀ i,
      Φ (a' a) (Fin.natAdd (n + 1) i) = B.point (σ a) (Fin.natAdd (n + 1) i) := by
    filter_upwards [anchors] with a ha i
    rw [free, ha.2.1 i]
  have fixed : ∀ᶠ a in atTop, Φ (a' a) (Fin.castAdd K (Fin.last n)) =
      H.value v.formula (Φ (a' a)) ^ power * u := by
    filter_upwards [anchors] with a ha
    rw [transverse _ (inside a), ha.2.2]
  exact H.transverse_fixed v.formula ok pos strict power u (Fin.last n) center
    (fun a => Φ (a' a)) conv σ hσ freeq fixed

#print axioms carried_transverse

end Hilbert16.CleanRoom.StageHistory
