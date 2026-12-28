import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideGauge
import Hilbert16.CleanRoom.Calculus.ScheduledSidePower
import Hilbert16.CleanRoom.Calculus.ScheduledSideScale
/-! # The common analytic divisor on a side domain

The side equation charges the later scales with the selected
weight and the last scale with its power term. The correction
cost is bounded by the same divisor on either lateral boundary.
Source: `02-flags.tex:581–630`, `03-separation.tex:435–481,799–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}
  {a x : ℝ} {S : Fin m → ℂ → ℂ} {s : Bool} {z : ℂ}

def sideCharge (p : Fin m) (A : ℝ) (S : Fin m → ℂ → ℂ) (z : ℂ) : ℂ :=
  2 + (2 * A : ℝ) * (∑ r ∈ Finset.univ.filter (p < ·), S r z) + 16 * (S p z / Complex.log (S p z))

theorem sideCharge_re (p : Fin m) (A : ℝ) (S : Fin m → ℂ → ℂ) (z : ℂ) :
    (sideCharge p A S z).re = 2 + 2 * A * (∑ r ∈ Finset.univ.filter (p < ·), (S r z).re) +
      16 * (S p z / Complex.log (S p z)).re := by
  simp [sideCharge, Complex.mul_re, Complex.re_sum]

theorem SideScales.log_regular (sc : SideScales T p a S)
    (large : ∀ z ∈ closure (sideCut T p a), 0 < (S p z).re) :
    DiffContOnCl ℂ (fun z => Complex.log (S p z)) (sideCut T p a) := by
  have slit (z) (hz : z ∈ closure (sideCut T p a)) : S p z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (large z hz))
  have reg := sc.regular p le_rfl
  exact ⟨fun z hz => (reg.differentiableOn z hz).clog (slit z (subset_closure hz)), reg.continuousOn.clog slit⟩

theorem SideScales.charge_regular (sc : SideScales T p a S)
    (large : ∀ z ∈ closure (sideCut T p a), 0 < (S p z).re)
    (late : ∀ z ∈ closure (sideCut T p a), 2 ≤ (Complex.log (S p z)).re) (A : ℝ) :
    DiffContOnCl ℂ (sideCharge p A S) (sideCut T p a) := by
  have nz (z) (hz : z ∈ closure (sideCut T p a)) : Complex.log (S p z) ≠ 0 := by
    intro eq
    have low := late z hz
    rw [eq, Complex.zero_re] at low
    norm_num at low
  have log := sc.log_regular large
  let I := Finset.univ.filter (p < ·)
  have diff : DifferentiableOn ℂ (∑ r ∈ I, S r) (sideCut T p a) :=
    DifferentiableOn.sum fun r hr => (sc.regular r (Finset.mem_filter.mp (show r ∈ I from hr)).2.le).differentiableOn
  have summable : DiffContOnCl ℂ (fun z => ∑ r ∈ I, S r z) (sideCut T p a) :=
    ⟨by rw [show (fun z => ∑ r ∈ I, S r z) = ∑ r ∈ I, S r from funext fun _ => (Finset.sum_apply ..).symm]; exact diff,
      continuousOn_finsetSum I fun r hr => (sc.regular r (Finset.mem_filter.mp hr).2.le).continuousOn⟩
  have quotient : DiffContOnCl ℂ (fun z => S p z / Complex.log (S p z)) (sideCut T p a) :=
    ⟨(sc.regular p le_rfl).differentiableOn.div log.differentiableOn (fun z hz => nz z (subset_closure hz)),
      (sc.regular p le_rfl).continuousOn.div log.continuousOn nz⟩
  have c : DiffContOnCl ℂ (fun _ => (2 : ℂ)) (sideCut T p a) := ⟨differentiableOn_const _, continuousOn_const⟩
  exact (c.add (summable.const_smul ((2 * A : ℝ) : ℂ))).add (quotient.const_smul (16 : ℂ))

theorem sideCharge_pos (A : ℝ) (A0 : 0 ≤ A) (large : ∀ r, p ≤ r → 0 < (S r z).re)
    (high : 2 ≤ (Complex.log (S p z)).re) : 0 ≤ (sideCharge p A S z).re := by
  rw [sideCharge_re]
  have sum : 0 ≤ ∑ r ∈ Finset.univ.filter (p < ·), (S r z).re :=
    Finset.sum_nonneg fun r hr => (large _ (Finset.mem_filter.mp hr).2.le).le
  have gauge := sideGauge_positive _ (large p le_rfl) high
  positivity

#print axioms SideScales.charge_regular
#print axioms sideCharge_pos

end Hilbert16.CleanRoom.Route
