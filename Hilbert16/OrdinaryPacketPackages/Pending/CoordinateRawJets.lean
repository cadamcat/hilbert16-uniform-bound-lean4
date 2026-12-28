import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
/-! # Size of the coordinate raw jets on prepared rooms -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Independent jets of the zero function vanish. -/
private theorem complexIndependentJet_zero_fun {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    rw [complexIndependentJet, ih]
    simp

/-- One independent derivative of a coordinate projection is `1`, `i`, or `0`. -/
private theorem coordProj_jet_one (j : Fin n) (slot : ComplexDerivativeSlot (n + k))
    (x : ComplexSpace (n + k)) :
    complexIndependentJet [slot] (fun y => y (Fin.castAdd k j)) x =
      if slot.1 = Fin.castAdd k j then if slot.2 then Complex.I else 1 else 0 := by
  obtain ⟨p, imag⟩ := slot
  let π : ComplexSpace (n + k) →L[ℝ] ℂ := ContinuousLinearMap.proj (Fin.castAdd k j)
  change fderiv ℝ (fun y => y (Fin.castAdd k j)) x
      (Pi.single p (if imag then Complex.I else 1)) = _
  have hπ : (fun y : ComplexSpace (n + k) => y (Fin.castAdd k j)) = π := rfl
  rw [hπ, π.fderiv, ContinuousLinearMap.proj_apply]
  by_cases hp : p = Fin.castAdd k j
  · subst hp
    rw [Pi.single_eq_same]
    simp
  · rw [Pi.single_eq_of_ne (show Fin.castAdd k j ≠ p from fun h => hp h.symm)]
    simp [hp]

/-- Two or more independent derivatives of a coordinate projection vanish. -/
private theorem coordProj_jet_ge_two (j : Fin n) (a b : ComplexDerivativeSlot (n + k))
    (tl : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet (a :: b :: tl) (fun y => y (Fin.castAdd k j)) = fun _ => 0 := by
  induction tl generalizing a b with
  | nil =>
    funext x
    change fderiv ℝ (complexIndependentJet [b] (fun y => y (Fin.castAdd k j))) x _ = 0
    have hb : complexIndependentJet [b] (fun y => y (Fin.castAdd k j)) =
        fun _ => if b.1 = Fin.castAdd k j then if b.2 then Complex.I else 1 else 0 := by
      funext y
      exact coordProj_jet_one j b y
    rw [hb, fderiv_const_apply]
    rfl
  | cons c tl ih =>
    funext x
    change fderiv ℝ
      (complexIndependentJet (b :: c :: tl) (fun y => y (Fin.castAdd k j))) x _ = 0
    rw [ih b c, fderiv_const_apply]
    rfl

/-- On a room of a test of `O`, the ordinary coordinate lies at distance less
than two from the germ, so its modulus is at most `|b j| + 2`. -/
private theorem ordinaryCoordinate_norm_le
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    (T : PacketTest F n b O) {sign' : Bool} {i : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign' i).domain) (j : Fin n) :
    ‖T.ordinary.value z j‖ ≤ |b j| + 2 := by
  have hval : T.ordinary.value z ∈ O.ordinary.larger :=
    (T.room_ordinary_range hz).2
  have hsub : O.ordinary.larger ⊆ (coordinatePrepare R).ordinary.larger := by
    rcases hPO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩
    exact hlarger
  have hprep : T.ordinary.value z ∈ (coordinatePrepare R).ordinary.larger := hsub hval
  have hroom : (coordinatePrepare R).ordinary = ballRoom R.ordinary 1 one_pos := rfl
  have hlarger : (ballRoom R.ordinary 1 one_pos).larger =
      R.ordinary.larger ∩ Metric.ball (fun t => (b t : ℂ)) (2 * 1) := rfl
  have hball : T.ordinary.value z ∈ Metric.ball (fun t => (b t : ℂ)) (2 * 1) := by
    rw [hroom, hlarger] at hprep
    exact hprep.2
  have hdist : dist (T.ordinary.value z) (fun t => (b t : ℂ)) < 2 := by
    rw [Metric.mem_ball] at hball
    simpa [mul_one] using hball
  have hdiff : ‖T.ordinary.value z - fun t => (b t : ℂ)‖ < 2 := by
    rwa [← dist_eq_norm]
  have hcd : ‖T.ordinary.value z j - (b j : ℂ)‖ < 2 :=
    (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)).1 hdiff j
  have h1 : ‖T.ordinary.value z j‖ ≤ ‖T.ordinary.value z j - (b j : ℂ)‖ + |b j| := by
    calc ‖T.ordinary.value z j‖
        = ‖T.ordinary.value z j - (b j : ℂ) + (b j : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖T.ordinary.value z j - (b j : ℂ)‖ + ‖(b j : ℂ)‖ := norm_add_le _ _
      _ = ‖T.ordinary.value z j - (b j : ℂ)‖ + |b j| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
  have hsum : ‖T.ordinary.value z j - (b j : ℂ)‖ + |b j| < |b j| + 2 := by
    linarith
  exact le_of_lt (lt_of_le_of_lt h1 hsum)

/-- On every room of a base test refining a prepared request, every jet of a
coordinate raw has modulus at most `|b j| + 2`: the ordinary input lies within
distance two of the germ, a first derivative of the coordinate is `1`, `i` or
`0`, and higher derivatives vanish.
Source: 04-calculus.tex:46–77,93–127,210–285. -/
theorem coordinateRawJet_norm_le (P : RealPacketField Tag F n b) (j : Fin n)
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    (sign' : Bool) (i : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign' i).domain) :
    ‖((coordinateOverlayEvaluation P j hPO E).raw sign α).jet word z‖ ≤ |b j| + 2 := by
  have hjet : ((coordinateOverlayEvaluation P j hPO E).raw sign α).jet word z =
      complexIndependentJet word (coordinateValue k j α) (T.input z) := rfl
  rw [hjet]
  by_cases hα : α.2 = 0
  · have hf : coordinateValue k j α = fun y => y (Fin.castAdd k j) := by
      funext y
      simp [coordinateValue, hα]
    rw [hf]
    cases word with
    | nil =>
      have hinput : T.input z (Fin.castAdd k j) = T.ordinary.value z j := by
        rw [PacketTest.input, Fin.append_left]
      change ‖T.input z (Fin.castAdd k j)‖ ≤ |b j| + 2
      rw [hinput]
      exact ordinaryCoordinate_norm_le hPO T hz j
    | cons slot rest =>
      cases rest with
      | nil =>
        rw [coordProj_jet_one j slot (T.input z)]
        split_ifs <;> simp [norm_zero, norm_one, Complex.norm_I] <;>
          linarith [abs_nonneg (b j)]
      | cons slot2 rest2 =>
        rw [coordProj_jet_ge_two j slot slot2 rest2]
        simp [norm_zero]
        linarith [abs_nonneg (b j)]
  · have hf : coordinateValue k j α = 0 := by
      funext y
      simp [coordinateValue, hα]
    rw [hf, complexIndependentJet_zero_fun word]
    simp [norm_zero]
    linarith [abs_nonneg (b j)]

end Hilbert16.OrdinaryPacketPackages
