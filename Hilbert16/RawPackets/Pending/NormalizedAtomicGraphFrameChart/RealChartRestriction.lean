import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LocalRecovery
/-! # Restricting real flag charts to fixed product rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Restrict only the independent domains and the selected reference
subsequence. All actual scale and background functions are retained.
Source: 02-flags.tex:192–259; 11-counting.tex:838–871. -/
def restrictedRealFlagChart {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (O : Set (Space n)) (U : Set (Space k))
    (hO : IsOpen O) (hb : b ∈ O) (hOsub : O ⊆ C.ordinaryDomain)
    (hU : IsOpen U) (hUsub : U ⊆ C.freeDomain)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hreference : ∀ q,
      (fun j => C.reference (σ q) (Fin.castAdd k j)) ∈ O ∧
      (fun j => C.reference (σ q) (Fin.natAdd n j)) ∈ U) :
    RealFlagCoordinates F n b where
  ordinaryDomain := O
  ordinary_open := hO
  ordinary_contains := hb
  freeDomain := U
  free_open := hU
  scale := C.scale
  scale_analytic := C.scale_analytic.mono (fun x hx => ⟨hOsub hx.1, hUsub hx.2⟩)
  background := C.background
  background_analytic := C.background_analytic.mono hOsub
  backgroundBound := C.backgroundBound
  backgroundBound_positive := C.backgroundBound_positive
  background_bounded := fun t ht => C.background_bounded t (hOsub ht)
  positive := fun t ht S hS i => C.positive t (hOsub ht) S (hUsub hS) i
  free_identity := fun t ht S hS j => C.free_identity t (hOsub ht) S (hUsub hS) j
  dependency := fun t ht S hS i hi => C.dependency t (hOsub ht) S (hUsub hS) i hi
  reference := C.reference ∘ σ
  reference_ordinary := fun q => (hreference q).1
  reference_free := fun q => (hreference q).2
  ordinary_limit := C.ordinary_limit.comp hσ.tendsto_atTop
  flag := C.flag.reindex σ hσ
  flag_saturated := C.flag_saturated.reindex σ hσ
  reference_scale := fun q => C.reference_scale (σ q)
  reference_background := fun q => C.reference_background (σ q)

/-- A covered tail gives a genuine chart on the smaller product domain;
the ordinary room is fixed and the actual functions remain the same.
Source: 02-flags.tex:192–259; 11-counting.tex:838–871. -/
theorem restrictedRealFlagChart_exists {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (O : Set (Space n)) (U : Set (Space k))
    (hO : IsOpen O) (hb : b ∈ O) (hOsub : O ⊆ C.ordinaryDomain)
    (hU : IsOpen U) (hUsub : U ⊆ C.freeDomain)
    (hcovered : ∀ᶠ q in atTop,
      (fun j => C.reference q (Fin.castAdd k j)) ∈ O ∧
      (fun j => C.reference q (Fin.natAdd n j)) ∈ U) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ), ∃ C' : RealFlagCoordinates F n b,
      C'.ordinaryDomain = O ∧ C'.freeDomain = U ∧ C'.domain ⊆ C.domain ∧
      C'.scale = C.scale ∧ C'.background = C.background ∧
      C'.flag = C.flag.reindex σ hσ ∧ ∀ q, C'.reference q = C.reference (σ q) := by
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp hcovered
  let σ : ℕ → ℕ := fun q => q + Q
  have hσ : StrictMono σ := fun a b hab => Nat.add_lt_add_right hab Q
  have hreference : ∀ q,
      (fun j => C.reference (σ q) (Fin.castAdd k j)) ∈ O ∧
      (fun j => C.reference (σ q) (Fin.natAdd n j)) ∈ U :=
    fun q => hQ (σ q) (by dsimp [σ]; omega)
  refine ⟨σ, hσ, restrictedRealFlagChart C O U hO hb hOsub hU hUsub σ hσ hreference,
    rfl, rfl, ?_, rfl, rfl, rfl, fun _ => rfl⟩
  exact fun x hx => ⟨hOsub hx.1, hUsub hx.2⟩

end Hilbert16.RawPackets
