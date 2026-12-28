import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar11
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierTerms2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
/-!
# EarlierTerms

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem earlier_child_terms_decay {p : Fin m} {ell : Space m} (hp : p.val + 1 < m)
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (h : V.History) (hpath : SamePacketPath G.test ((V.state h).family.test ()))
    (hlifts : ((V.state h).evaluation ()).lift = (G.evaluation ()).lift)
    (hchoice : ChildCollarChoice G a earlier h) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ u in atTop, ∀ sign (b : ℝ), b ∈ earlierChildSet C p ell a →
      ∀ z ∈ (((V.state h).family.test ()).geometry.room sign p).collar, z.re = u →
      z ∈ ((V.state h).evaluation ()).domain sign
        (PacketLabel.child p (prefixCoefficients ell p) b) →
        ‖Complex.exp (((a - b : ℝ) : ℂ) *
            ((((V.state h).family.test ()).geometry.determination sign p).scale p z)) *
          (((V.state h).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) b)).jet [] z‖ ≤
        K * Real.exp (-c * ((V.state h).family.test ()).path.joinCost p u) := by
  classical
  let S := earlierChildSet C p ell a
  have hS : S.Finite := earlierChildSet_finite C p ell a
  let prec : ℝ → ℝ := fun c => if hc : c ∈ S then (earlier c hc).precision else 1
  let konst : ℝ → ℝ := fun c => if hc : c ∈ S then (earlier c hc).constant else 1
  let ts := hS.toFinset
  obtain ⟨K, hK, hKge⟩ : ∃ K : ℝ, 0 < K ∧ ∀ c (hc : c ∈ S), (earlier c hc).constant ≤ K := by
    by_cases hne : S.Nonempty
    · have hts : ts.Nonempty := by
        obtain ⟨c, hc⟩ := hne
        exact ⟨c, hS.mem_toFinset.mpr hc⟩
      let img := ts.image konst
      have himg : img.Nonempty := by
        obtain ⟨c, hc⟩ := hts
        exact ⟨konst c, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
      let m := img.max' himg
      have hmpos : 0 < m := by
        unfold m
        obtain ⟨c, hc, hcEq⟩ := Finset.mem_image.mp (img.max'_mem himg)
        have hcS : c ∈ S := hS.mem_toFinset.mp hc
        have hconst : konst c = (earlier c hcS).constant := by simp [konst, dite_eq_left hcS]
        rw [← hcEq, hconst]
        exact (earlier c hcS).constant_positive
      refine ⟨m, hmpos, ?_⟩
      intro c hc
      have hcF : c ∈ ts := hS.mem_toFinset.mpr hc
      have hmem : konst c ∈ img := Finset.mem_image.mpr ⟨c, hcF, rfl⟩
      have hle : konst c ≤ m := by
        unfold m
        exact Finset.le_max' img (konst c) hmem
      simpa [konst, dite_eq_left hc] using hle
    · exact ⟨1, by norm_num, fun c hc => (hne ⟨c, hc⟩).elim⟩
  obtain ⟨c0, hc0, hc0le⟩ : ∃ c0 : ℝ, 0 < c0 ∧ ∀ c (hc : c ∈ S),
      c0 ≤ (5 / 8) * (earlier c hc).precision := by
    by_cases hne : S.Nonempty
    · have hts : ts.Nonempty := by
        obtain ⟨c, hc⟩ := hne
        exact ⟨c, hS.mem_toFinset.mpr hc⟩
      let img := ts.image prec
      have himg : img.Nonempty := by
        obtain ⟨c, hc⟩ := hts
        exact ⟨prec c, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
      let m := img.min' himg
      have hmpos : 0 < m := by
        unfold m
        obtain ⟨c, hc, hcEq⟩ := Finset.mem_image.mp (img.min'_mem himg)
        have hcS : c ∈ S := hS.mem_toFinset.mp hc
        have hprec : prec c = (earlier c hcS).precision := by simp [prec, dite_eq_left hcS]
        rw [← hcEq, hprec]
        exact (earlier c hcS).precision_positive
      refine ⟨m / 2, div_pos hmpos (by norm_num), ?_⟩
      intro c hc
      have hcF : c ∈ ts := hS.mem_toFinset.mpr hc
      have hmem : prec c ∈ img := Finset.mem_image.mpr ⟨c, hcF, rfl⟩
      have hle : m ≤ prec c := by
        unfold m
        exact Finset.min'_le img (prec c) hmem
      have hprec : prec c = (earlier c hc).precision := by simp [prec, dite_eq_left hc]
      rw [hprec] at hle
      have hhalf : m / 2 ≤ (earlier c hc).precision / 2 :=
        div_le_div_of_nonneg_right hle (by norm_num)
      have hfive : (earlier c hc).precision / 2 ≤
          (5 / 8) * (earlier c hc).precision := by
        calc (earlier c hc).precision / 2
            = (1 / 2) * (earlier c hc).precision := by ring
          _ ≤ (5 / 8) * (earlier c hc).precision :=
            mul_le_mul_of_nonneg_right (by norm_num)
              (earlier c hc).precision_positive.le
      exact hhalf.trans hfive
    · exact ⟨1, by norm_num, fun c hc => (hne ⟨c, hc⟩).elim⟩
  let T := (V.state h).family.test ()
  have herr : ∀ᶠ u in atTop, T.geometry.error.value u ≤ (1 : ℝ) / 8 := by
    have hlt : ∀ᶠ u in atTop, T.geometry.error.value u < (1 : ℝ) / 8 :=
      (tendsto_order.mp T.geometry.error.tends_zero).2 ((1 : ℝ) / 8) (by norm_num)
    exact hlt.mono fun _ hu => hu.le
  have hreadyAll : ∀ᶠ u in atTop, ∀ c ∈ S, ∀ hc : c ∈ S,
      (earlier c hc).far.threshold.Ready G.test.path u := by
    rw [Filter.eventually_all_finite hS]
    intro c hc
    refine (upgrade_far_eventually G (earlier c hc).far).mono ?_
    intro u hu _hc
    exact hu
  have hcollarAll : ∀ᶠ u in atTop, ∀ c ∈ S, ∀ hc : c ∈ S, ∀ sign (z : ℂ), z.re = u →
      z ∈ (T.geometry.room sign p).collar →
      z ∈ ((earlier c hc).selected.geometry.room sign p).fringe ∧
        ((earlier c hc).selected.geometry.room sign p).good z.re +
          ((earlier c hc).selected.geometry.room sign p).collarWidth z.re <
            signedHeight sign z := by
    rw [Filter.eventually_all_finite hS]
    intro c hc
    refine (earlier_collar_eventually G (earlier c hc) h hpath hchoice.taylor
      (hchoice.epsilon_earlier c hc)).mono ?_
    intro u hu _hc sign z hre hz
    exact hu sign z hre hz
  refine ⟨K, c0, hK, hc0, ?_⟩
  refine (herr.and (hreadyAll.and hcollarAll)).mono ?_
  intro u ⟨huErr, huReady, huCol⟩ sign child hchild z hz hre hdom
  have hplace := huCol child hchild hchild sign z hre hz
  have herrz : T.geometry.error.value z.re ≤ 1 / 8 := by simpa [hre] using huErr
  have hreadyZ : (earlier child hchild).far.threshold.Ready G.test.path z.re := by
    rw [hre]
    exact huReady child hchild hchild
  have hone := earlier_one_child_on_collar hp G a child hchild.2 (earlier child hchild) h hpath
    hlifts
    (hchoice.epsilon_absorb child hchild) sign z hz herrz hplace.1 hplace.2
    hreadyZ hdom
  set J := T.path.joinCost p u
  have hJeq : T.path.joinCost p z.re = J := by simp [J, hre]
  have hstart : (T.geometry.room sign p).start < u := by simpa [hre] using hz.1.1
  have hrate : 0 < T.path.rate p u := T.geometry.rates_positive sign p u hstart
  have hJnonneg : 0 ≤ J := by
    unfold J
    rw [FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hdecay : -(5 / 8) * (earlier child hchild).precision * J ≤ -c0 * J := by
    have hmul : c0 * J ≤ (5 / 8) * (earlier child hchild).precision * J :=
      mul_le_mul_of_nonneg_right (hc0le child hchild) hJnonneg
    linarith
  have hconst : (earlier child hchild).constant ≤ K := hKge child hchild
  calc ‖Complex.exp (((a - child : ℝ) : ℂ) *
          ((T.geometry.determination sign p).scale p z)) *
        (((V.state h).evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) child)).jet [] z‖
      ≤ (earlier child hchild).constant *
          Real.exp (-(5 / 8) * (earlier child hchild).precision * J) := by
        simpa [T, hJeq] using hone
    _ ≤ (earlier child hchild).constant * Real.exp (-c0 * J) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdecay)
          (earlier child hchild).constant_positive.le
    _ ≤ K * Real.exp (-c0 * J) :=
        mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
