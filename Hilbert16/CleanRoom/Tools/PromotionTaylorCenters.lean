import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionAxisDisplacement
import Hilbert16.CleanRoom.Tools.PromotionCenterStability
import Hilbert16.CleanRoom.Tools.PromotionTaylorStability
import Hilbert16.CleanRoom.TrackedRegime
/-! # The uniform promoted Taylor estimate at the actual center

First transfer the lower Taylor coefficients from the measured
center to the zero of the regular derivative at the retained
ordinary arguments. Then use the physical derivative value to
bound the displacement and Taylor remainder. All constants are
fixed for these power estimates. Source: `05-elimination.tex:836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  (Y : Endpoint source) {parent r precision : ℕ} {z : Fin Y.n}
  {x y u : ℕ → Space (Y.n+Y.k)} {s t : ℕ → ℕ}

set_option maxHeartbeats 3200000 in
/-- The measured center and the exact zero of the promoted
coordinate may differ in their other ordinary arguments by a
higher power of the current width. The resulting Taylor bound
holds at the actual physical point. -/
theorem promoted_taylor_at_actual_center (direction : Y.NormalizedDirection parent z r) (large : 1 < r)
    (precise : r ≤ precision) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y u : ℕ → Space (Y.n+Y.k)} {s t : ℕ → ℕ},
      Tracks Y.anchors.point Y.b x s → Tracks Y.anchors.point Y.b y t →
      (∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ Y.field.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) →
      (∀ᶠ a in atTop, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
        (Y.slots (Fin.last Y.d)).value (x a) = 0) →
      (∀ᶠ a in atTop, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
        (Y.slots (Fin.last Y.d)).value (y a) = 0) →
      ∀ ρ : ℕ → ℝ, (∀ᶠ a in atTop, 0 < ρ a) → Tendsto ρ atTop (𝓝 0) →
      (∀ᶠ a in atTop, ∀ j, j ≠ Fin.castAdd Y.k z → dist (x a j) (y a j) ≤ A * ρ a^precision) →
      (∀ᶠ a in atTop, ∀ q < r,
        |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (y a)| ≤ B * ρ a^(r-q)) →
      (∀ᶠ a in atTop, ∀ j, j ≠ Fin.castAdd Y.k z → x a j = u a j) →
      Tendsto (fun a => u a-x a) atTop (𝓝 0) →
      (∀ᶠ a in atTop, |ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
        (Y.slots (Fin.last Y.d)).value (u a)| ≤ ρ a) →
      ∀ᶠ a in atTop, |(Y.slots (Fin.last Y.d)).value (u a)| ≤ K * ρ a^r := by
  obtain ⟨K,hK,center⟩ := Y.normalized_center_stability direction large A hA
  obtain ⟨L,hL,jets⟩ := Y.jet_variation_on_tracking (Fin.last Y.d) r
  obtain ⟨D,hD,dis⟩ := Y.normalized_axis_displacement direction large
  obtain ⟨C,hC,taylor⟩ := Y.uniform_taylor_on_tracking (Fin.last Y.d) r (by omega) z
    D (B+L*K) hD.le (by positivity)
  refine ⟨C,hC,?_⟩
  intro x y u s t tx ty hx hy sameFree gapX gapY ρ positive lim off lower same near physical
  have ppos : 0 < precision := by omega
  have lim' : Tendsto (fun a => ρ a^precision) atTop (𝓝 0) := by simpa [zero_pow ppos.ne'] using lim.pow precision
  have distBound := center tx ty hx hy sameFree gapX gapY
    (fun a => ρ a^precision) (positive.mono fun _ h => pow_pos h _) lim' off
  have nearY : Tendsto (fun a => y a-x a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using lim'.const_mul K)
    exact distBound.mono fun a ha => by rwa [dist_eq_norm] at ha
  have variation := jets tx hx sameFree nearY
  have trueLower : ∀ᶠ a in atTop, ∀ q < r,
      |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (x a)| ≤
        (B+L*K)*ρ a^(r-q) := by
    filter_upwards [variation,distBound,lower,positive,lim.eventually (gt_mem_nhds one_pos)] with a hj hd hl hp hu q hq
    let f := ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
    have err := hj (List.replicate q (Fin.castAdd Y.k z)) (by simp; omega)
    change |f (y a) - f (x a)| ≤ L * dist (y a) (x a) at err
    change |f (x a)| ≤ (B+L*K)*ρ a^(r-q)
    have pow : ρ a^precision ≤ ρ a^(r-q) := pow_le_pow_of_le_one hp.le hu.le (by omega)
    calc
      |f (x a)| = |f (y a) - (f (y a)-f (x a))| := by rw [sub_sub_cancel]
      _ ≤ |f (y a)| + |f (y a)-f (x a)| := abs_sub _ _
      _ ≤ B*ρ a^(r-q) + L*(K*ρ a^precision) :=
        add_le_add (hl q hq) (err.trans (mul_le_mul_of_nonneg_left hd hL.le))
      _ ≤ (B+L*K)*ρ a^(r-q) := by
        rw [add_mul,mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow hK.le) hL.le)
  let value := fun a => ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
    (Y.slots (Fin.last Y.d)).value (u a)
  have displacement := dis tx hx same near value gapX (Eventually.of_forall fun _ => rfl)
  have shift : ∀ᶠ a in atTop, dist (u a) (x a) ≤ D * ρ a := by
    filter_upwards [displacement,physical] with a hd hp
    exact hd.trans (mul_le_mul_of_nonneg_left hp hD.le)
  exact taylor ρ positive lim tx hx same shift trueLower

#print axioms promoted_taylor_at_actual_center

end Hilbert16.CleanRoom.Endpoint
