import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.CollarInward
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.LaterTerms1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
/-!
# LaterTerms

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem eventually_collar_quarter_lower (hist : V.History) (p : Fin m) :
    ∀ᶠ u in atTop, ∀ sign (z : ℂ),
      z ∈ (((V.state hist).family.test ()).geometry.room sign p).collar →
      z.re = u →
      ((V.state hist).family.test ()).geometry.epsilon p *
          ((V.state hist).family.test ()).path.joinCost p u / 4 ≤
        ((((V.state hist).family.test ()).geometry.determination sign p).scale p z).re := by
  let G := ((V.state hist).family.test ()).geometry
  let P := ((V.state hist).family.test ()).path
  have herr : ∀ᶠ u in atTop, G.error.value u ≤ (1 : ℝ) / 100 := by
    have hlt : ∀ᶠ u in atTop, G.error.value u < (1 : ℝ) / 100 :=
      (tendsto_order.mp G.error.tends_zero).2 _ (by norm_num : (0 : ℝ) < 1 / 100)
    exact hlt.mono fun _ hu => hu.le
  filter_upwards [herr] with u hu sign z hz hre
  have hstart : (G.room sign p).start < z.re := hz.1.1
  have hrate : 0 < P.rate p z.re := G.rates_positive sign p z.re hstart
  have hwidth := G.collar_width_quarter sign p z.re hstart
  have herror : G.error.value z.re ≤ 1 / 100 := by
    rw [hre]
    exact hu
  have hthin := quarter_collar_is_thin (P.rate p z.re) (G.epsilon p)
    ((G.room sign p).collarWidth z.re) (G.error.value z.re) hrate (G.epsilon_positive p).le
    (G.error.nonnegative z.re) herror hwidth
  have hbase := collar_scale_re_lower G sign p z hz hthin
  have hexp_half : (1 : ℝ) / 2 ≤ Real.exp (-G.error.value z.re) := by
    have hsub : (1 : ℝ) / 2 ≤ 1 - G.error.value z.re := by linarith
    have hexp : 1 - G.error.value z.re ≤ Real.exp (-G.error.value z.re) := by
      linarith [Real.add_one_le_exp (-G.error.value z.re)]
    exact hsub.trans hexp
  have hJpos : 0 < P.joinCost p z.re := div_pos (Real.exp_pos _) hrate
  have hcoe : 0 ≤ G.epsilon p * P.joinCost p z.re / 2 :=
    div_nonneg (mul_nonneg (G.epsilon_positive p).le hJpos.le) (by norm_num)
  have hquarter : G.epsilon p * P.joinCost p u / 4 ≤
      Real.exp (-G.error.value z.re) * G.epsilon p * P.joinCost p z.re / 2 := by
    calc
      G.epsilon p * P.joinCost p u / 4
          = (1 / 2) * (G.epsilon p * P.joinCost p z.re / 2) := by
            rw [hre]; ring
      _ ≤ Real.exp (-G.error.value z.re) * (G.epsilon p * P.joinCost p z.re / 2) :=
            mul_le_mul_of_nonneg_right hexp_half hcoe
      _ = Real.exp (-G.error.value z.re) * G.epsilon p * P.joinCost p z.re / 2 := by ring
  exact hquarter.trans hbase

theorem later_child_terms_decay {p : Fin m} {ell : Space m} (hp : p.val + 1 < m)
    (a : ℝ) (h : V.History) (hzeroth : [] ∈ (V.state h).request.derivatives) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ u in atTop, ∀ sign (b : ℝ), a < b →
      ((sign, PacketLabel.child p (prefixCoefficients ell p) b) ∈ (V.state h).request.labels ∨
        ({sign := sign, label := PacketLabel.child p (prefixCoefficients ell p) b,
          backgroundNode := none, owner := p, region := .fringe} : PacketDomainUse m) ∈
            (V.state h).request.domainUses) →
      ∀ z ∈ (((V.state h).family.test ()).geometry.room sign p).collar, z.re = u →
        ‖Complex.exp (((a - b : ℝ) : ℂ) *
            ((((V.state h).family.test ()).geometry.determination sign p).scale p z)) *
          (((V.state h).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) b)).jet [] z‖ ≤
        K * Real.exp (-c * ((V.state h).family.test ()).path.joinCost p u) := by
  let S := V.state h
  let T := S.family.test ()
  let G := T.geometry
  let P := T.path
  let E := S.evaluation ()
  let R := S.request
  let Bnd := S.bounds
  let next : Fin m := ⟨p.val + 1, hp⟩
  let α := prefixCoefficients ell p
  let use : Bool → ℝ → PacketDomainUse m := fun sign t =>
    {sign := sign, label := PacketLabel.child p α t, backgroundNode := none, owner := p,
      region := .fringe}
  let laterL : Set ℝ :=
    {t | ∃ sign, (sign, PacketLabel.child p α t) ∈ R.labels ∧ a < t}
  let laterU : Set ℝ := {t | ∃ sign, use sign t ∈ R.domainUses ∧ a < t}
  let later : Set ℝ := laterL ∪ laterU
  have hfinL : laterL.Finite := by
    let emb : laterL → {x // x ∈ R.labels} := fun t =>
      ⟨(Classical.choose t.property, PacketLabel.child p α t.val),
        (Classical.choose_spec t.property).1⟩
    have hinj : Function.Injective emb := by
      intro t1 t2 hEq
      apply Subtype.ext
      have hchild : PacketLabel.child p α t1.val = PacketLabel.child p α t2.val :=
        congrArg Prod.snd (congrArg Subtype.val hEq)
      exact child_exponent_injective α hchild
    exact Finite.of_injective emb hinj
  have hfinU : laterU.Finite := by
    haveI : Finite {x // x ∈ R.domainUses} := (List.finite_toSet R.domainUses).to_subtype
    let emb : laterU → {x // x ∈ R.domainUses} := fun t =>
      ⟨use (Classical.choose t.property) t.val, (Classical.choose_spec t.property).1⟩
    have hinj : Function.Injective emb := by
      intro t1 t2 hEq
      apply Subtype.ext
      have hchild : PacketLabel.child p α t1.val = PacketLabel.child p α t2.val :=
        congrArg PacketDomainUse.label (congrArg Subtype.val hEq)
      exact child_exponent_injective α hchild
    exact Finite.of_injective emb hinj
  have hfin : later.Finite := hfinL.union hfinU
  by_cases hne : later.Nonempty
  · obtain ⟨bmin, hmin⟩ := hfin.isPWO.exists_minimal hne
    have hbmin_mem : bmin ∈ later := (minimal_mem_iff.mp hmin).1
    have habmin : a < bmin := by
      rcases hbmin_mem with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    let δ : ℝ := bmin - a
    have hδ : 0 < δ := sub_pos.mpr habmin
    let ε : ℝ := G.epsilon p
    have hε : 0 < ε := G.epsilon_positive p
    let C : ℝ := Bnd.constant
    have hC : 0 < C := Bnd.constant_positive
    let c : ℝ := ε * δ / 8
    have hc : 0 < c := div_pos (mul_pos hε hδ) (by norm_num)
    let η : ℝ := ε * δ / (8 * C)
    have hη : 0 < η := div_pos (mul_pos hε hδ) (mul_pos (by norm_num) hC)
    have hCη : C * η = ε * δ / 8 := by
      simp only [η]
      field_simp
    let Dent : ℝ := P.enteringExceptional next
    let K : ℝ := Real.exp (C * Dent)
    have hK : 0 < K := Real.exp_pos _
    have hbmin_le : ∀ y ∈ later, bmin ≤ y := by
      intro y hy
      rcases le_total y bmin with hle | hle
      · exact le_of_eq ((minimal_mem_iff.mp hmin).2 hy hle)
      · exact hle
    refine ⟨K, c, hK, hc, ?_⟩
    filter_upwards [eventually_next_real_le hp h hη, eventually_collar_quarter_lower h p,
        eventually_bounds_ready h, eventually_ge_atTop (T.workingAnchor - R.backstep)]
        with u hu_next hu_low hu_ready hu_anchor
    intro sign b hab hdemand z hz hre
    have hbmem : b ∈ later := by
      rcases hdemand with hlabel | huse
      · exact Or.inl ⟨sign, hlabel, hab⟩
      · exact Or.inr ⟨sign, huse, hab⟩
    have hgap : δ ≤ b - a := by linarith [hbmin_le b hbmem]
    have hab_le : a - b ≤ -δ := by linarith
    have hmain : T.MainDemandAt R sign ⟨next.castSucc, Fin.snoc α b⟩ z := by
      have hin := collar_inward_next G hp hz
      rcases hdemand with hlabel | huse
      · rw [child_label_eq_castSucc hp b] at hlabel
        exact Or.inl ⟨next, Fin.snoc α b, rfl, hlabel, ⟨hin.1, hin.2.2.le⟩⟩
      · refine Or.inr ⟨use sign b, huse, rfl, rfl, child_label_eq_castSucc hp b, ?_, ?_⟩
        · refine Or.inr (Or.inl ⟨?_, rfl⟩)
          show p.val + 1 = (PacketLabel.child p α b).1.val
          rw [child_label_eq_castSucc hp b]
          rfl
        · exact BandRoom.collar_subset_fringe (G.room sign p) hz
    rw [child_label_eq_castSucc hp b]
    have hin := collar_inward_next G hp hz
    have hbelow : z ∈ (G.room sign next).belowSide := ⟨hin.1, hin.2.2.le⟩
    have hready_z : Bnd.threshold.Ready P z.re := by
      rw [hre]
      exact hu_ready
    have hanchor_z : T.workingAnchor - R.backstep ≤ z.re := by
      rw [hre]
      exact hu_anchor
    have hraw := Bnd.raw_growth () sign next (Fin.snoc α b) [] hzeroth z
      ⟨⟨hbelow, hanchor_z, hready_z⟩, hmain⟩
    let Zp : ℂ := (G.determination sign p).scale p z
    let Zn : ℂ := (G.determination sign next).scale next z
    let J : ℝ := P.joinCost p u
    have hZp : ε * J / 4 ≤ Zp.re := by
      simpa [Zp, ε, J, hre] using hu_low sign z hz hre
    have hZn : Zn.re ≤ η * J := by
      simpa [Zn, next, J] using hu_next sign z hz hre
    have hJpos : 0 ≤ J := by
      have hrate : 0 < P.rate p u := G.rates_positive sign p u (by rw [← hre]; exact hz.1.1)
      simpa [J, FreePath.joinCost, FreePath.scale] using (div_pos (Real.exp_pos _) hrate).le
    have hRe_le : (a - b) * Zp.re ≤ -((ε * δ) / 4) * J := by
      have hnonpos : a - b ≤ 0 := by linarith
      have hcoe : 0 ≤ (ε * J) / 4 := div_nonneg (mul_nonneg hε.le hJpos) (by norm_num)
      calc
        (a - b) * Zp.re ≤ (a - b) * ((ε * J) / 4) :=
          mul_le_mul_of_nonpos_left hZp hnonpos
        _ ≤ (-δ) * ((ε * J) / 4) := mul_le_mul_of_nonneg_right hab_le hcoe
        _ = -((ε * δ) / 4) * J := by ring
    have hZn_le : C * Zn.re ≤ ((ε * δ) / 8) * J := by
      calc
        C * Zn.re ≤ C * (η * J) := mul_le_mul_of_nonneg_left hZn hC.le
        _ = (C * η) * J := by ring
        _ = ((ε * δ) / 8) * J := by rw [hCη]
    have hsum : (a - b) * Zp.re + C * Zn.re + C * Dent ≤ -c * J + C * Dent := by
      have hstep : (a - b) * Zp.re + C * Zn.re ≤
          -((ε * δ) / 4) * J + ((ε * δ) / 8) * J :=
        add_le_add hRe_le hZn_le
      have htwo : -((ε * δ) / 4) * J + ((ε * δ) / 8) * J = -((ε * δ) / 8) * J := by ring
      calc
        (a - b) * Zp.re + C * Zn.re + C * Dent
            ≤ (-((ε * δ) / 4) * J + ((ε * δ) / 8) * J) + C * Dent :=
              add_le_add hstep (le_refl (C * Dent))
        _ = -((ε * δ) / 8) * J + C * Dent := by rw [htwo]
        _ = -c * J + C * Dent := by rw [show c = (ε * δ) / 8 from rfl]
    have hraw_norm : ‖(E.raw sign ⟨next.castSucc, Fin.snoc α b⟩).jet [] z‖ ≤
        Real.exp (C * Zn.re + C * Dent) := by
      simpa [Zn, Dent, C] using norm_le_exp_of_logPlusNorm_le hraw
    calc
      ‖Complex.exp (((a - b : ℝ) : ℂ) * Zp) *
          (E.raw sign ⟨next.castSucc, Fin.snoc α b⟩).jet [] z‖
          ≤ ‖Complex.exp (((a - b : ℝ) : ℂ) * Zp)‖ *
              ‖(E.raw sign ⟨next.castSucc, Fin.snoc α b⟩).jet [] z‖ :=
            norm_mul_le _ _
      _ = Real.exp ((a - b) * Zp.re) *
            ‖(E.raw sign ⟨next.castSucc, Fin.snoc α b⟩).jet [] z‖ := by
            rw [Complex.norm_exp, Complex.re_ofReal_mul]
      _ ≤ Real.exp ((a - b) * Zp.re) * Real.exp (C * Zn.re + C * Dent) :=
            mul_le_mul_of_nonneg_left hraw_norm (Real.exp_pos _).le
      _ = Real.exp ((a - b) * Zp.re + (C * Zn.re + C * Dent)) := by
            rw [← Real.exp_add]
      _ ≤ Real.exp (-c * J + C * Dent) := by
            apply Real.exp_le_exp.mpr
            have hassoc : (a - b) * Zp.re + (C * Zn.re + C * Dent) =
                (a - b) * Zp.re + C * Zn.re + C * Dent := by ring
            rw [hassoc]
            exact hsum
      _ = Real.exp (C * Dent) * Real.exp (-c * J) := by
            rw [show -c * J + C * Dent = C * Dent + (-c * J) by ring, Real.exp_add]
      _ = K * Real.exp (-c * P.joinCost p u) := by simp [K, J]
  · refine ⟨1, 1, by norm_num, by norm_num, Eventually.of_forall fun _ sign b hab hlabel _ _ _ => ?_⟩
    rcases hlabel with h | h
    · exact (hne ⟨b, Or.inl ⟨sign, h, hab⟩⟩).elim
    · exact (hne ⟨b, Or.inr ⟨sign, h, hab⟩⟩).elim

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
