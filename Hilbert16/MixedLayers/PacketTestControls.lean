import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Common controls of packet tests relative to a background map -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Common ordinary, background and free-path controls of a packet test, relative to a fixed
background map and ordinary box. The constants and the geometry-error modulus are fixed before the
test. The first two ordinary jets are bounded by the common constant past the common start, and
the geometry error is bounded by the modulus on the whole forward range.
Source: `08-mixed.tex:118–140,615–628,1138–1155,1285–1297,1510–1520`; `04-calculus.tex:46–70`. -/
def PacketTestControls (background : ComplexSpace n → Fin m → ℂ) (box : Set (ComplexSpace n))
    {W : PacketRequest m n k b} (M : ℝ) (pw : ℕ) (εg : VanishingModulus) (T : PacketTest F n b W) :
    Prop :=
  (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ box) ∧
    (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → ∀ l,
      (T.geometry.determination sign j).background z l = background (T.ordinary.value z) l) ∧
    (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.start < z.re →
      |z.im| < T.ordinary.halfWidth → |z.im| ≤ 1 → ∀ l,
      |((T.geometry.determination sign j).background z l).im| ≤ M * |z.im|) ∧
    (∀ (i : Fin n) (a : ℕ), 0 < a → a ≤ 2 → ∀ u : ℝ,
        T.geometry.commonStart < u → (u : ℂ) ∈ T.ordinary.domain →
          ‖realJet a (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ M) ∧
    (∀ (l : Fin m) (u : ℝ), T.geometry.commonStart < u →
      |deriv (fun v => T.path.referenceBackground v l) u| ≤ M) ∧
    (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 → ∀ l,
      ‖background (T.ordinary.value z) l - (T.path.referenceBackground z.re l : ℂ)‖ ≤ M * |z.im|) ∧
    FollowsFreeRules T.path ∧
    T.geometry.constant ≤ M ∧ T.geometry.bufferPower ≤ pw ∧
    T.geometry.polylogPower ≤ pw ∧
    (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εg.value u) ∧
    (∀ (u : ℝ) (l : Fin m), T.geometry.commonStart < u →
      |T.path.referenceBackground u l| ≤ M) ∧
    ∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 →
      ‖T.ordinary.value z - fun i => (T.ordinary.real_reference z.re i : ℂ)‖ ≤ M * |z.im|

end Hilbert16.MixedLayers
