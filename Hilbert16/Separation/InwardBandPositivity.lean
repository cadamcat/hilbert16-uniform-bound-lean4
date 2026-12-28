import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.FinalTerminal
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
Points below an inward final side lie between both inward side graphs.
Root clipping supplies the opposite-side margin at negative root heights;
nonroot rooms have positive signed height. The actual final barriers are
therefore positive throughout each such room below its new side, and their
raw errors have a common modulus from the already selected floor.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A point in a clipped room below its inward side satisfies both
inward side bounds, including when its signed root height is negative. -/
theorem mem_side_graph_of_rootClippedRoom_below (geometry : AngularGeometry P)
    (p : Fin m) {start : ℝ} (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ)
    (hside : ∀ sign u, start < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    {sign : Bool} {z : ℂ} (hz : z ∈ (rootClippedRoom geometry sign p).domain)
    (hlate : start < z.re) (hbelow : signedHeight sign z < side sign z.re) :
    z ∈ {w : ℂ | start < w.re ∧ ∀ s, signedHeight s w < side s w.re} := by
  have hcommon := hstart.trans_lt hlate
  have hopstart : (geometry.room (!sign) p).start < z.re := by
    rw [geometry.common_start]
    exact hcommon
  have hopgood := ((geometry.room (!sign) p).collar_small z.re hopstart).1
  have hopside := (hside (!sign) z.re hlate).1
  have hnot : signedHeight (!sign) z = -signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have hop : signedHeight (!sign) z < side (!sign) z.re := by
    rw [hnot]
    by_cases hp : p.val = 0
    · have hlower := hz.2.1
      change (if p.val = 0 then max ((geometry.room sign p).lower z.re)
        (-(geometry.room (!sign) p).good z.re / 4) else
        (geometry.room sign p).lower z.re) < signedHeight sign z at hlower
      rw [ite_eq_left hp] at hlower
      have hquarter := (le_max_right _ _).trans_lt hlower
      linarith
    · have hpositive := signedHeight_positive_of_nonroot geometry
        (Nat.pos_of_ne_zero hp) (rootClippedRoom_domain_subset geometry sign p hz)
      linarith
  refine ⟨hlate, ?_⟩
  intro s
  by_cases hs : s = sign
  · simpa only [hs] using hbelow
  · have hsnot : s = !sign := by
      cases sign <;> cases s
      · exact (hs rfl).elim
      · rfl
      · rfl
      · exact (hs rfl).elim
    rw [hsnot]
    exact hop

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Actual corrected positivity between the graphs gives positivity of
both the terminal and explicit final barriers below the inward side in
the entire clipped final band, including collars and negative root heights. -/
theorem final_barriers_pos_below_side (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) {start ub W K : ℝ}
    {bias : ℂ → ℂ} (hstart : (A.test i).geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ)
    (hside : ∀ sign u, start < u → side sign u ∈
      Ioo (((A.test i).geometry.room sign p).good u) (((A.test i).geometry.room sign p).side u))
    (hpositive : ∀ z ∈ {w : ℂ | start < w.re ∧ ∀ s, signedHeight s w < side s w.re},
      0 < (inwardBiasedCoupledBarrier G i ub bias W K z).re)
    {sign : Bool} {z : ℂ}
    (hz : z ∈ (rootClippedRoom (A.test i).geometry sign p).domain)
    (hlate : start < z.re) (hbelow : signedHeight sign z < side sign z.re) :
    0 < (terminalInwardBarrier G i sign ub W K bias z).re ∧
      0 < (scalePowerBarrier (Complex.exp (Complex.exp z) - bias z)
        (subtractiveLogLift (Complex.exp z) (bias z)) K).re := by
  have hgraph := mem_side_graph_of_rootClippedRoom_below (A.test i).geometry p
    hstart side hside hz hlate hbelow
  have hfull := mem_rootClipped_fullCoupledDomain_of_side_bounds (A.test i).geometry p
    (hstart.trans_lt hlate) (fun s => (hgraph.2 s).trans (hside s z.re hlate).2)
  have hvalue := hpositive z hgraph
  have hterminal := terminalInwardBarrier_smallest_eq_corrected Q hp ub W K bias
    (rootClippedRoom_domain_subset (A.test i).geometry sign p hz) hfull
  have hmodel := inwardBiasedCoupledBarrier_smallest_eq_exp_model Q hp ub W K bias hfull
  exact ⟨by rwa [hterminal], by rwa [← hmodel]⟩

/-- One vanishing modulus bounds the actual terminal/raw error on every
member's entire original final band from an existing bias floor. No new
cut or memberwise decay threshold is selected. -/
theorem exists_final_terminal_raw_error (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hlast : p.val + 1 = m)
    {bias : ℂ → ℂ} {floor : ℝ}
    (hlimit : Tendsto bias (comap Complex.re atTop) (𝓝 0))
    (hbounded : ∀ z : ℂ, floor ≤ z.re → ‖bias z‖ ≤ 1) :
    ∃ error : VanishingModulus, ∀ (i : ι) (sign : Bool) (ub W K : ℝ) (z : ℂ),
      floor ≤ z.re → z ∈ ((A.test i).geometry.room sign p).domain →
      (A.test i).geometry.error.value z.re ≤ 1 →
      18 ≤ (A.test i).path.referenceLog p z.re → 2 ≤ K → K ≤ 4 →
      ‖terminalInwardBarrier G i sign ub W K bias z -
        ((A.test i).geometry.determination sign p).barrier p W K z‖ ≤ error.value z.re := by
  obtain ⟨modulus, hmodulus⟩ := exists_vertical_decay_modulus_from_floor hlimit hbounded
  let error : VanishingModulus :=
    { value := fun u => 2 * modulus.value u
      nonnegative := fun u => mul_nonneg (by norm_num) (modulus.nonnegative u)
      tends_zero := by simpa only [mul_zero] using modulus.tends_zero.const_mul 2 }
  refine ⟨error, ?_⟩
  intro i sign ub W K z hfloor hz herror hreference hK hKupper
  have hp : p = (A.test i).path.smallestNode := by
    apply Fin.ext
    have h := (A.test i).path.smallest_last
    omega
  exact (norm_terminalInwardBarrier_smallest_sub_raw_le (ub := ub) (W := W) Q hp hz
    herror hreference hK hKupper (hbounded z hfloor)).trans
      (mul_le_mul_of_nonneg_left (hmodulus z hfloor) (by norm_num))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.mem_side_graph_of_rootClippedRoom_below
#print axioms Hilbert16.Separation.final_barriers_pos_below_side
#print axioms Hilbert16.Separation.exists_final_terminal_raw_error
