import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.AngularControls
import Hilbert16.Separation.InwardDefining
import Hilbert16.Separation.InwardNarrowing
import Hilbert16.Separation.InwardReplacementRooms
import Hilbert16.Separation.InwardRoomWidths
import Hilbert16.Separation.InwardRooms
import Hilbert16.Separation.InwardSideInstantiation
import Hilbert16.Separation.NarrowedDomains
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TailNarrowing
/-!
# The inward side narrowing with its constant and polylogarithmic power

`exists_inward_side_narrowing` with two more conclusions: the narrowed geometry's constant is the one
the width bounds choose, `max constant (max (4D) (4D·constant/ε_p))`, and its polylogarithmic power is
the original one (the error and buffer identities are already in the conclusion). The uniform chain
needs them to bound the narrowings of a proxy family in common (Separation/ProxyNarrowingControls.lean).
Source: 03-separation.tex:413–433,1336–1427 (1358–1360).
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {p : Fin m}

/-- Variant of `exists_inwardRoom_width_bounds` recording the exact value of the width constant `C'`. -/
private lemma exists_inwardRoom_width_bounds_controls (geometry : AngularGeometry P)
    (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (D : ℝ) (hD : 0 < D)
    (hgap : ∀ sign u, start < u →
      geometry.epsilon p / (D * (P.rate p u) ^ 2) ≤
        side sign u - (geometry.room sign p).good u) :
    let rooms := fun sign => inwardRoom (geometry.room sign p) start (side sign)
      (by rw [geometry.common_start]; exact hstart) (hcontinuous sign) (hside sign)
    ∃ C' : ℝ, 0 < C' ∧ geometry.constant ≤ C' ∧
      C' = max geometry.constant (max (4 * D) (4 * D * geometry.constant / geometry.epsilon p)) ∧
      ∀ sign u, start < u →
        geometry.epsilon p / (C' * (P.rate p u) ^ 2) ≤ (rooms sign).collarWidth u ∧
        1 / (C' * P.rate p u * (1 + P.referenceLog p u) ^
          max geometry.bufferPower (geometry.polylogPower + 1)) ≤ (rooms sign).sideWidth u := by
  let C' := max geometry.constant
    (max (4 * D) (4 * D * geometry.constant / geometry.epsilon p))
  have hC : geometry.constant ≤ C' := le_max_left _ _
  have hCpos := geometry.constant_positive.trans_le hC
  have hDC : 4 * D ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hDCepsilon : 4 * D * geometry.constant ≤ C' * geometry.epsilon p := by
    apply (div_le_iff₀ (geometry.epsilon_positive p)).mp
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C', hCpos, hC, rfl, ?_⟩
  intro sign u hu
  have hcommon := hstart.trans_lt hu
  have hroom : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hroomStart : (geometry.room sign p).start ≤ start := by
    rwa [geometry.common_start]
  have hrate := geometry.rates_positive sign p u hroom
  refine ⟨inwardRoom_collar_lower (hstart := hroomStart) (hcontinuous := hcontinuous sign)
    (hside := hside sign) (geometry.epsilon_positive p).le hrate geometry.constant_positive hD
    hC hDC (geometry.collar_width_lower sign p u hroom) (hgap sign u hu), ?_⟩
  exact inwardRoom_side_lower_of_rate_le_power
    (hstart := hroomStart) (hcontinuous := hcontinuous sign) (hside := hside sign)
    hrate (by linarith only [geometry.reference_positive sign p p u hroom])
    geometry.constant_positive hD hC hDCepsilon (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    (rate_le_reference_power geometry p hcommon) (geometry.side_width_lower sign p u hroom)
    (hgap sign u hu)

/-- Prescribed zero sides with quantitative margins give a narrowing whose constant is the width
constant and whose polylogarithmic power is the original one.
Source: 03-separation.tex:413–433. -/
theorem exists_inward_side_narrowing_controls (geometry : AngularGeometry P)
    (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start ≤ u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (barrier : ℂ → ℂ) (rawError : VanishingModulus) (D : ℝ) (hD : 0 < D)
    (hzero : ∀ sign u, start < u → (barrier (atHeight sign u (side sign u))).re = 0)
    (hgap : ∀ sign u, start < u →
      geometry.epsilon p / (D * (P.rate p u) ^ 2) ≤
        side sign u - (geometry.room sign p).good u)
    (hpositive : ∀ z ∈ {w : ℂ | start < w.re ∧
      ∀ sign, signedHeight sign w < side sign w.re}, 0 < (barrier z).re)
    (hraw : ∀ sign z, z ∈ (rootClippedRoom geometry sign p).domain → start < z.re →
      z ∈ coupledDomain (rootClippedGeometry geometry) sign p →
      ‖barrier z - (geometry.determination sign p).barrier p
        geometry.sideWeight geometry.sidePower z‖ ≤ rawError.value z.re) :
    ∃ N : AngularNarrowing geometry p,
      N.geometry.commonStart = start ∧
      (∀ sign j, (N.geometry.room sign j).domain ⊆
        (rootClippedRoom geometry sign j).domain ∩ {z : ℂ | start < z.re}) ∧
      (∀ sign, (N.geometry.room sign p).side = side sign) ∧
      (∀ sign, N.geometry.sideDefining sign p =
        inwardBarrierExtension geometry p start side barrier sign) ∧
      N.geometry.sideWeight = geometry.sideWeight ∧
      N.geometry.sidePower = geometry.sidePower ∧
      (∀ u, N.geometry.error.value u = geometry.error.value u + rawError.value u) ∧
      N.geometry.bufferPower = max geometry.bufferPower (geometry.polylogPower + 1) ∧
      fullCoupledDomain N.geometry p =
        {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} ∧
      IsOpen (fullCoupledDomain N.geometry p) ∧
      (∀ sign, EqOn (N.geometry.sideDefining sign p) barrier
        (closure (fullCoupledDomain N.geometry p))) ∧
      N.geometry.constant ≤
        max geometry.constant (max (4 * D) (4 * D * geometry.constant / geometry.epsilon p)) ∧
      N.geometry.polylogPower = geometry.polylogPower := by
  classical
  let clipped := rootClippedGeometry geometry
  let base := tailAngularGeometry clipped start hstart
  obtain ⟨constant, _, hconstant, hCeq, hwidth⟩ := exists_inwardRoom_width_bounds_controls
    (p := p) clipped start hstart side hcontinuous (fun sign u hu => hside sign u hu.le)
    D hD hgap
  let error : VanishingModulus :=
    { value := fun u => geometry.error.value u + rawError.value u
      nonnegative := fun u => add_nonneg (geometry.error.nonnegative u) (rawError.nonnegative u)
      tends_zero := by simpa only [add_zero] using geometry.error.tends_zero.add rawError.tends_zero }
  let prepared := enlargeAngularControls base constant hconstant
    (max geometry.bufferPower (geometry.polylogPower + 1)) (le_max_left _ _)
    error (fun u => le_add_of_nonneg_right (rawError.nonnegative u))
  have hrooms (sign : Bool) (j : Fin m) {z : ℂ}
      (hz : z ∈ (prepared.room sign j).domain) :
      z ∈ (rootClippedRoom geometry sign j).domain ∩ {w : ℂ | start < w.re} := by
    refine ⟨⟨?_, hz.2⟩, hz.1⟩
    change (geometry.room sign j).start < z.re
    rw [geometry.common_start]
    exact hstart.trans_lt hz.1
  obtain ⟨hdefZero, hdefApproximation, hdefPositive, hdefClosure⟩ :=
    inwardBarrierExtension_defining_data geometry p hstart side hcontinuous hside
      barrier rawError hzero hpositive hraw
  let data : InwardSideData prepared p :=
    { side := side
      continuous_side := hcontinuous
      between := fun sign u hu => hside sign u hu.le
      defining := inwardBarrierExtension geometry p start side barrier
      zero := hdefZero
      approximation := fun sign z hz =>
        hdefApproximation sign z (hrooms sign p hz).1 (hrooms sign p hz).2
      positive := fun sign z hz hbelow =>
        hdefPositive sign z (hrooms sign p hz).1 (hrooms sign p hz).2 hbelow
      collar_lower := fun sign u hu => (hwidth sign u hu).1
      side_width_lower := fun sign u hu => (hwidth sign u hu).2 }
  let narrow := inwardSideNarrowing data
  let N : AngularNarrowing geometry p :=
    { geometry := narrow.geometry
      domains := fun sign j z hz =>
        (rootClippedTailNarrowing geometry p start hstart).domains sign j
          (narrow.domains sign j hz)
      logarithms := fun _ _ => rfl
      backgrounds := fun _ _ => rfl
      weight := le_rfl
      power := le_rfl
      inner_epsilon := fun _ _ => rfl
      inner_joins := fun _ _ _ _ _ _ => rfl
      inner_rooms := fun _ _ _ hj _ _ => ⟨if_neg (ne_of_lt hj), if_neg (ne_of_lt hj)⟩
      coupled_subset := fun sign z hz =>
        (rootClippedTailNarrowing geometry p start hstart).coupled_subset sign
          (narrow.coupled_subset sign hz) }
  have hdomains (sign : Bool) (j : Fin m) : (N.geometry.room sign j).domain ⊆
      (rootClippedRoom geometry sign j).domain ∩ {z : ℂ | start < z.re} :=
    fun z hz => hrooms sign j (narrow.domains sign j hz)
  have hNside (sign : Bool) : (N.geometry.room sign p).side = side sign := by
    funext u
    change (if p = p then side sign u else _) = side sign u
    simp only [ite_true]
  have hNdefining (sign : Bool) : N.geometry.sideDefining sign p =
      inwardBarrierExtension geometry p start side barrier sign := by
    change (if p = p then inwardBarrierExtension geometry p start side barrier sign else _) = _
    simp only [ite_true]
  have hgraph := fullCoupledDomain_eq_inward_graph N hstart rfl
    (fun sign j z hz => (hdomains sign j hz).1) side hNside
    (fun sign u hu => (hside sign u hu.le).1)
  have hopen : IsOpen {z : ℂ | start < z.re ∧
      ∀ sign, signedHeight sign z < side sign z.re} := by
    have heq : {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} =
        {z : ℂ | start < z.re} ∩ ⋂ sign : Bool, {z : ℂ | signedHeight sign z < side sign z.re} := by
      ext z
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_iInter_of_finite fun sign => isOpen_lt
        (show Continuous (signedHeight sign) from continuous_const.mul Complex.continuous_im)
        ((hcontinuous sign).comp Complex.continuous_re))
  refine ⟨N, rfl, hdomains, hNside, hNdefining, rfl, rfl, fun _ => rfl, rfl,
    hgraph, ?_, ?_, hCeq.le, rfl⟩
  · rw [hgraph]
    exact hopen
  · intro sign
    rw [hNdefining sign, hgraph]
    exact hdefClosure sign

end Hilbert16.Separation
