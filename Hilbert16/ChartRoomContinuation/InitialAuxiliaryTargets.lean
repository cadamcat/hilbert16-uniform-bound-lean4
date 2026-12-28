import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryHeight
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.Separation.GoodPhase
/-! # The original ordinary targets at a sample and its good point -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators

/-- The finitely many join angles of a fixed chart family have a common
positive lower bound. Source: `03-separation.tex:39–43,142–147`. -/
theorem fixed_chart_angle_floor
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}
    (E : FlagChartExtension C) (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ i j, θ ≤ (A.test i).geometry.epsilon j := by
  classical
  rcases isEmpty_or_nonempty ι with empty | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_pos, fun i => (empty.false i).elim⟩
  rcases isEmpty_or_nonempty (Fin m) with empty | ⟨⟨j₀⟩⟩
  · exact ⟨1, one_pos, fun _ j => (empty.false j).elim⟩
  obtain ⟨side, eps, fixed⟩ := rooms.2
  let angles := Finset.univ.image eps
  have nonempty : angles.Nonempty := ⟨eps j₀, Finset.mem_image_of_mem eps (Finset.mem_univ j₀)⟩
  let θ := angles.min' nonempty
  have θMem : θ ∈ angles := Finset.min'_mem angles nonempty
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp θMem
  have θPositive : 0 < θ := by
    rw [← hj, ← (fixed i₀).2 j]
    exact (A.test i₀).geometry.epsilon_positive j
  refine ⟨θ, θPositive, fun i l => ?_⟩
  rw [(fixed i).2 l]
  exact Finset.min'_le angles (eps l) (Finset.mem_image_of_mem eps (Finset.mem_univ l))

private theorem ordinary_taylor_at_room_point
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : OrdinaryTaylorControl A R.taylorOrder) (i : ι) (sign : Bool) (j : Fin m)
    {z : ℂ} (inside : z ∈ ((A.test i).geometry.room sign j).domain) (l : Fin n) :
    ‖(A.test i).ordinary.value z l - ∑ a ∈ Finset.range (R.taylorOrder + 1),
      (Complex.I * (z.im : ℂ)) ^ a / (a.factorial : ℂ) *
        ((A.test i).ordinary.sourceJet a z.re l : ℂ)‖ ≤ H.constant * |z.im| ^ (R.taylorOrder + 1) := by
  have point : (z.re : ℂ) + Complex.I * z.im = z := by
    apply Complex.ext <;> simp
  have forward := (A.test i).cut_le_re_of_mem_room inside
  simpa only [point, realTaylor, OrdinaryTest.sourceJet_complex] using
    H.comparison i sign j l z.re z.im (by rwa [point]) forward

/-- A sample in the lower half of a good collar and the actual good point
have the same real anchor. Their ordinary values satisfy the common Taylor
bound, and their signed heights satisfy one squared-tangent gap estimate for
the whole family. Source: `02-flags.tex:581–619`, `04-calculus.tex:46–57,695–745,795–812`. -/
theorem initialBand_auxiliary_targets
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}
    (E : FlagChartExtension C) (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R.taylorOrder) {c : ℝ} (scalePositive : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ i sign j (z : ℂ),
      ((A.test i).geometry.room sign j).start < z.re →
      let room := (A.test i).geometry.room sign j
      let g := room.good z.re
      let w := atHeight sign z.re g
      g - room.collarWidth z.re ≤ signedHeight sign z →
      signedHeight sign z ≤ g - room.collarWidth z.re / 2 →
      c * A.angularHeightModulus.value z.re < Real.pi / 2 →
      z ∈ room.domain ∧ w ∈ room.domain ∧ w ∈ (A.test i).ordinary.domain ∧
      |z.im| < |w.im| ∧ |w.im| ≤ A.angularHeightModulus.value z.re ∧
      η * |w.im| ^ 3 ≤ |Real.tan (c * z.im) ^ 2 - Real.tan (c * w.im) ^ 2| ∧
      ∀ p : ℂ, p = z ∨ p = w → ∀ l,
        ‖(A.test i).ordinary.value p l - ∑ a ∈ Finset.range (R.taylorOrder + 1),
          (Complex.I * (p.im : ℂ)) ^ a / (a.factorial : ℂ) *
            ((A.test i).ordinary.sourceJet a z.re l : ℂ)‖ ≤ H.constant * |p.im| ^ (R.taylorOrder + 1) := by
  obtain ⟨θ, θPositive, angleLower⟩ := fixed_chart_angle_floor E A rooms
  obtain ⟨η, ηPositive, separation⟩ := initialBand_auxiliary_good_separation A θPositive angleLower scalePositive
  refine ⟨η, ηPositive, ?_⟩
  intro i sign j z late room g w lower upper small
  have goodPositive : 0 < g := (room.collar_small z.re late).1
  have wRoom : w ∈ room.domain := good_height_mem_band room late
  have wRe : w.re = z.re := atHeight_re sign z.re g
  have wAbs : |w.im| = g := by
    change |(atHeight sign z.re g).im| = g
    rw [atHeight_im]
    cases sign <;> simp [lateralSign, abs_of_pos goodPositive]
  have wSmall : |w.im| ≤ A.angularHeightModulus.value z.re := by
    have bound := A.angular_height_bound i sign j wRoom
    rwa [wRe] at bound
  have gPole : c * g < Real.pi / 2 := by
    rw [← wAbs]
    exact (mul_le_mul_of_nonneg_left wSmall scalePositive.le).trans_lt small
  obtain ⟨sampleRoom, _, vLarge, vLt, gap⟩ :=
    separation i sign j z.re (signedHeight sign z) late lower upper gPole
  have zRoom : z ∈ room.domain := by simpa only [atHeight_signedHeight] using sampleRoom
  have vPositive : 0 < signedHeight sign z := (mul_pos (by norm_num) goodPositive).trans vLarge
  have zAbs : |z.im| = signedHeight sign z := by
    have eq : |signedHeight sign z| = |z.im| := by cases sign <;> simp [signedHeight, lateralSign]
    exact eq.symm.trans (abs_of_pos vPositive)
  have tanZ : Real.tan (c * signedHeight sign z) ^ 2 = Real.tan (c * z.im) ^ 2 := by
    cases sign <;> simp [signedHeight, lateralSign, Real.tan_neg]
  have tanW : Real.tan (c * w.im) ^ 2 = Real.tan (c * g) ^ 2 := by
    change Real.tan (c * (atHeight sign z.re g).im) ^ 2 = Real.tan (c * g) ^ 2
    rw [atHeight_im]
    cases sign <;> simp [lateralSign, Real.tan_neg]
  have signedGap : η * |w.im| ^ 3 ≤ |Real.tan (c * z.im) ^ 2 - Real.tan (c * w.im) ^ 2| := by
    rw [wAbs, tanW, ← tanZ, abs_sub_comm]
    exact gap.trans (le_abs_self _)
  refine ⟨zRoom, wRoom, ((A.test i).room_ordinary_range wRoom).1, ?_, wSmall, signedGap, ?_⟩
  · rwa [zAbs, wAbs]
  · intro p position l
    rcases position with rfl | rfl
    · exact ordinary_taylor_at_room_point A H i sign j zRoom l
    · simpa only [wRe] using ordinary_taylor_at_room_point A H i sign j wRoom l

#print axioms initialBand_auxiliary_targets

end Hilbert16.FramePolynomial.ChartRoomAssembly
