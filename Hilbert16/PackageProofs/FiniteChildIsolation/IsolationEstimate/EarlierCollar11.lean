import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar10
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar2
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar3
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar4
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar9
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem earlier_collar_eventually {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {c : ℝ} (U : EarlierChildUpgrade G c) (h : V.History)
    (hpath : SamePacketPath G.test ((V.state h).family.test ()))
    (horder : 2 ≤ (V.state h).request.taylorOrder)
    (heps : 2 * ((V.state h).family.test ()).geometry.epsilon p ≤ U.selected.geometry.epsilon p) :
    ∀ᶠ u in atTop, ∀ sign (z : ℂ), z.re = u →
      z ∈ (((V.state h).family.test ()).geometry.room sign p).collar →
      z ∈ (U.selected.geometry.room sign p).fringe ∧
        (U.selected.geometry.room sign p).good z.re +
          (U.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
  let Ttest := (V.state h).family.test ()
  let Htest := (V.state U.contourHistory).family.test ()
  let T := Ttest.geometry
  let H := Htest.geometry
  let S := U.selected.geometry
  have hfree : Ttest.path.freeLog = Htest.path.freeLog :=
    hpath.1.symm.trans U.contour_path.1
  have hlogs : Ttest.path.referenceLog = Htest.path.referenceLog :=
    hpath.2.1.symm.trans U.contour_path.2.1
  have hbg : Ttest.path.referenceBackground = Htest.path.referenceBackground :=
    hpath.2.2.1.symm.trans U.contour_path.2.2.1
  have hrate : ∀ i u, Ttest.path.rate i u = Htest.path.rate i u :=
    fun i u => ec_rate_eq_of_log hlogs i u
  let Afam := (V.state h).family
  let Bfam := (V.state U.contourHistory).family
  have hm : 0 < m := p.pos
  let Lconst : ℝ :=
    (((V.state h).request.taylorOrder + 1 : ℕ) : ℝ) * Afam.commonBound +
    (((V.state U.contourHistory).request.taylorOrder + 1 : ℕ) : ℝ) * Bfam.commonBound
  have hL0 : 0 ≤ Lconst := by
    have hA : 0 ≤ Afam.commonBound := Afam.commonBound_positive.le
    have hB : 0 ≤ Bfam.commonBound := Bfam.commonBound_positive.le
    positivity
  have hdiff : ∀ sign j l z, z ∈ (T.room sign j).domain → z ∈ (S.room sign j).domain →
      |z.im| ≤ 1 →
      ‖(S.determination sign j).background z l - (T.determination sign j).background z l‖ ≤
        Lconst * |z.im| ^ 3 := by
    intro sign j l z hzT hzS hv
    have hzH : z ∈ (H.room sign j).domain := U.selected.domains sign j hzS
    have hcubic :=
      ec_background_cubic (l := l) Afam Bfam hm horder U.contour_order hbg hzT hzH hv
    rw [U.selected.backgrounds sign j, norm_sub_rev]
    exact hcubic
  have hM : ∀ i u, T.commonStart < u →
      |deriv (fun v => Ttest.path.referenceBackground v i) u| ≤ Afam.commonBound :=
    fun i u hu => ec_abs_deriv_background Afam hm i hu
  obtain ⟨Csens, hCpos, U0, hsens⟩ :=
    ec_log_sensitivity T S hfree hlogs hL0 hdiff hM
  have hclose : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
      atHeight sign u v ∈ (T.room sign j).domain →
      atHeight sign u v ∈ (S.room sign j).domain → |v| ≤ 1 → U0 ≤ u →
      |ecPhase T sign j j u v - ecPhase S sign j j u v| ≤
        Csens * Ttest.path.rate j u * |v| ^ 3 := by
    intro sign j v u hTm hSm hv hU
    have him : |(atHeight sign u v).im| = |v| := by
      rw [ec_atHeight_im, abs_mul]
      have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      rw [hs, one_mul]
    have hre : (atHeight sign u v).re = u := ec_atHeight_re sign u v
    have hlogn := hsens sign j j (atHeight sign u v) le_rfl hTm hSm
      (by simpa only [him] using hv) (by simpa only [hre] using hU)
    rw [him, hre, norm_sub_rev] at hlogn
    exact (ec_phase_dist T S (sign := sign) (j := j) (l := j) (u := u) (v := v)).trans hlogn
  have hunder := ec_all_goods_under_sides T S hrate hCpos.le hclose
  have hclear := ec_collar_clears T S hrate hCpos.le hclose heps hunder
  filter_upwards [hclear, eventually_gt_atTop S.commonStart] with u hu hSu
  intro sign z hre hz
  set v := signedHeight sign z
  have habs : |v - (T.room sign p).good u| < (T.room sign p).collarWidth u := by
    simpa [v, hre] using hz.2
  rcases abs_lt.mp habs with ⟨hlowv, hupv⟩
  have hstartS : (S.room sign p).start < u := by rw [S.common_start]; exact hSu
  rcases (S.room sign p).ordered u hstartS with ⟨hloword, _, hupord⟩
  have hcw := (S.room sign p).collar_positive u hstartS
  have hsw := (S.room sign p).side_positive u hstartS
  have habove : (S.room sign p).good u + (S.room sign p).collarWidth u < v := by
    linarith [hlowv, (hu sign).1]
  have hbelow : v < (S.room sign p).side u := by linarith [hupv, (hu sign).2]
  have hdomL : (S.room sign p).lower u < v := by linarith [hloword, habove, hcw]
  have hdomU : v < (S.room sign p).upper u := by linarith [hbelow, hupord, hsw]
  have hfrL : (S.room sign p).good u - (S.room sign p).collarWidth u < v := by linarith [habove, hcw]
  refine ⟨?_, ?_⟩
  · change z ∈ (S.room sign p).fringe
    simp only [BandRoom.fringe, BandRoom.domain, Set.mem_ofPred_eq]
    rw [hre]
    refine ⟨⟨hstartS, ?_, ?_⟩, ?_, ?_⟩
    · simpa [v] using hdomL
    · simpa [v] using hdomU
    · simpa [v] using hfrL
    · simpa [v] using hbelow.le
  · rw [hre]
    simpa [v] using habove

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
