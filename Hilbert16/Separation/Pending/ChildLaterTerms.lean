import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.DependentScale
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.Separation.ChildCollarChoice
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.JoinEnvelope
/-!
# Later children on the new collar

On the level-`p` collar of a later state, each requested later child `b > a` of
the prefix contributes `exp ((a - b) Z_p) raw_b`, which is `O(exp (−c V_p))`: the
label growth of the requested child is `o(V_p)` on the collar and the positive
gap `b − a` wins against `Re Z_p ≍ ε_p V_p`.
Source: 03-separation.tex:1092–1099.
-/

noncomputable section

namespace Hilbert16.Separation

open Classical Filter Asymptotics Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}


private theorem eventually_forall_list {α ι : Type*} {l : Filter α} {L : List ι}
    {p : ι → α → Prop} (h : ∀ e ∈ L, ∀ᶠ x in l, p e x) :
    ∀ᶠ x in l, ∀ e ∈ L, p e x := by
  induction L with
  | nil => exact Eventually.of_forall fun _ e he => by cases he
  | cons a L ih =>
    have ha := h a (by simp)
    have htail := ih fun e he => h e (List.mem_cons_of_mem _ he)
    filter_upwards [ha, htail] with x hxa hxt e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hxa
    · exact hxt e he

private theorem eventually_bounds_ready (hist : V.History) :
    ∀ᶠ u in atTop, (V.state hist).bounds.threshold.Ready
      ((V.state hist).family.test ()).path u := by
  apply eventually_forall_list
  intro e he
  exact (((V.state hist).bounds.comparisons_diverge () e he).eventually
    (eventually_ge_atTop e.2))

private theorem eventually_referenceLog_antitone (P : FreePath F) (G : AngularGeometry P) :
    ∀ᶠ u in atTop, Antitone (fun t : Fin m => P.referenceLog t u) := by
  let pairs := (Finset.univ : Finset (Fin m × Fin m)).toList
  have hpairs : ∀ pair ∈ pairs, ∀ᶠ u in atTop,
      pair.1 < pair.2 → P.referenceLog pair.2 u ≤ P.referenceLog pair.1 u := by
    intro pair _
    by_cases hlt : pair.1 < pair.2
    · refine ((G.gap_diverges pair.1 pair.2 hlt).eventually (eventually_ge_atTop 0)).mono ?_
      intro u hu _
      linarith
    · exact Eventually.of_forall fun _ h => (hlt h).elim
  refine (eventually_forall_list hpairs).mono ?_
  intro u hu i j hij
  rcases lt_or_eq_of_le hij with hlt | heq
  · exact hu (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _)) hlt
  · rw [heq]

private theorem child_label_eq_castSucc {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (t : ℝ) :
    PacketLabel.child p (prefixCoefficients ell p) t =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, Fin.snoc (prefixCoefficients ell p) t⟩ :=
  rfl

private theorem child_exponent_injective {j : Fin m} (α : Space j.val) {t1 t2 : ℝ}
    (h : PacketLabel.child j α t1 = PacketLabel.child j α t2) : t1 = t2 := by
  simp only [PacketLabel.child] at h
  injection h with _ hsnoc
  have := congrFun hsnoc (Fin.last j.val)
  simpa [Fin.snoc_last] using this

/-- Far on the collar, the next band's own real part is an arbitrary positive
multiple of the parent join cost. The state's background join supplies the gap;
no level-`p` coupling is used. -/
private theorem eventually_next_real_le {p : Fin m} (hp : p.val + 1 < m)
    (hist : V.History) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in atTop, ∀ sign (z : ℂ),
      z ∈ (((V.state hist).family.test ()).geometry.room sign p).collar →
      z.re = u →
      ((((V.state hist).family.test ()).geometry.determination sign
          ⟨p.val + 1, hp⟩).scale ⟨p.val + 1, hp⟩ z).re ≤
        η * ((V.state hist).family.test ()).path.joinCost p u := by
  let S := V.state hist
  let T := S.family.test ()
  let G := T.geometry
  let P := T.path
  let E := S.evaluation ()
  let Bnd := S.bounds
  let next : Fin m := ⟨p.val + 1, hp⟩
  let C := Bnd.constant
  let jp := Bnd.joinPrecision
  have hC : 0 < C := Bnd.constant_positive
  have hjp : 0 < jp := Bnd.joinPrecision_positive
  obtain ⟨gapMul, hgapMul, hordered⟩ :=
    Hilbert16.ChildIsolation.exists_ordered_next_scale_bound F
  obtain ⟨Tlin, hTlin⟩ := eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos hjp (mul_pos two_pos hgapMul)))
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp
    ((isLittleO_exp_neg_mul_rpow_atTop (div_pos hjp two_pos) (1 : ℝ)).bound
      (div_pos (half_pos hη) hC))
  obtain ⟨T_half, hT_half_ge, hExpHalf⟩ :=
    exists_exp_half_le_scaled_exp_div_of_polylog S.family.commonBound (1 : ℝ)
      S.family.polylogBound S.family.commonBound_positive one_pos
  let Jneed : ℝ := max J0 1
  let Tlin0 : ℝ := max Tlin 0
  let Tbase : ℝ := max T_half Tlin0
  let T0 : ℝ := max Tbase (2 * Real.log Jneed)
  have herr : ∀ᶠ u in atTop, G.error.value u ≤ min (η / 2) 1 := by
    have hlt : ∀ᶠ u in atTop, G.error.value u < min (η / 2) 1 :=
      (tendsto_order.mp G.error.tends_zero).2 _ (lt_min (half_pos hη) one_pos)
    exact hlt.mono fun _ hu => hu.le
  filter_upwards [herr, eventually_referenceLog_antitone P G, eventually_bounds_ready hist,
      (G.reference_diverges p).eventually (eventually_ge_atTop T0)] with
    u herr_u hanti hready hf
  intro sign z hz hre
  have hstart : (G.room sign p).start < u := by
    rw [← hre]
    exact hz.1.1
  let f : ℝ := P.referenceLog p u
  let J : ℝ := P.joinCost p u
  have hf_half : T_half ≤ f :=
    (le_max_left T_half Tlin0).trans ((le_max_left Tbase _).trans hf)
  have hf_lin : Tlin ≤ f :=
    (le_max_left Tlin 0).trans
      ((le_max_right T_half Tlin0).trans ((le_max_left Tbase _).trans hf))
  have hf0 : 0 ≤ f :=
    (le_max_right Tlin 0).trans
      ((le_max_right T_half Tlin0).trans ((le_max_left Tbase _).trans hf))
  have hf_log : 2 * Real.log Jneed ≤ f := (le_max_right Tbase _).trans hf
  have hf1 : 1 ≤ f := hT_half_ge.trans hf_half
  have hrate_pos : 0 < P.rate p u := G.rates_positive sign p u hstart
  have hJpos : 0 < J := by
    simpa [J, FreePath.joinCost, FreePath.scale] using div_pos (Real.exp_pos _) hrate_pos
  have hconst : G.constant ≤ S.family.commonBound := S.family.geometry_bound ()
  have hpoly : G.polylogPower ≤ S.family.polylogBound := S.family.polylog_bound ()
  have hlog0 : 0 ≤ Real.log f := Real.log_nonneg hf1
  have hbase : 1 ≤ 1 + Real.log f := by linarith
  have hpow : (1 + Real.log f) ^ G.polylogPower ≤
      (1 + Real.log f) ^ S.family.polylogBound :=
    pow_le_pow_right₀ hbase hpoly
  have hrate_le : P.rate p u ≤
      S.family.commonBound * f * (1 + Real.log f) ^ S.family.polylogBound := by
    calc
      P.rate p u ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
        (G.real_rate_bounds sign p p u hstart).2
      _ ≤ S.family.commonBound * f * (1 + Real.log f) ^ G.polylogPower := by
        have hcf : G.constant * f ≤ S.family.commonBound * f :=
          mul_le_mul_of_nonneg_right hconst (by linarith : 0 ≤ f)
        exact mul_le_mul_of_nonneg_right hcf (pow_nonneg (by linarith) _)
      _ ≤ S.family.commonBound * f * (1 + Real.log f) ^ S.family.polylogBound :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg S.family.commonBound_positive.le (by linarith : 0 ≤ f))
  have hExp : Real.exp (f / 2) ≤ J := by
    have hL := hExpHalf f (P.rate p u) hf_half hrate_pos hrate_le
    calc
      Real.exp (f / 2) ≤ 1 * (Real.exp f / P.rate p u) := hL
      _ = Real.exp f / P.rate p u := by rw [one_mul]
      _ = P.scale p u / P.rate p u := by simp [FreePath.scale, f]
      _ = J := by simp [J, FreePath.joinCost]
  have hJneed_pos : 0 < Jneed := lt_of_lt_of_le one_pos (le_max_right J0 1)
  have hJneed_le : Jneed ≤ Real.exp (f / 2) := by
    rw [← Real.exp_log hJneed_pos]
    exact Real.exp_le_exp.mpr (by linarith : Real.log Jneed ≤ f / 2)
  have hJ_big : Jneed ≤ J := hJneed_le.trans hExp
  have hJ0_le : J0 ≤ J := (le_max_left J0 1).trans hJ_big
  have hc_lin : 0 < jp / (2 * gapMul) := div_pos hjp (mul_pos two_pos hgapMul)
  have hlin_raw := hTlin f hf_lin
  have hlin_exp : f ≤ (jp / (2 * gapMul)) * Real.exp (f / 2) := by
    have hraw := hlin_raw
    rw [pow_one, Real.norm_eq_abs, abs_of_nonneg hf0] at hraw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hraw
    refine le_trans hraw (mul_le_mul_of_nonneg_left ?_ hc_lin.le)
    exact Real.exp_le_exp.mpr (le_of_eq (by ring))
  have hgap_f : gapMul * f ≤ (jp / 2) * Real.exp (f / 2) := by
    have hdiv : (2 * gapMul / jp) * f ≤ Real.exp (f / 2) := by
      have hEq : (2 * gapMul / jp) * f = f / (jp / (2 * gapMul)) := by
        field_simp
      rw [hEq]
      exact (div_le_iff₀ hc_lin).mpr (by simpa [mul_comm] using hlin_exp)
    have hmul : gapMul * f = (jp / 2) * ((2 * gapMul / jp) * f) := by
      field_simp
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hdiv (div_nonneg hjp.le (by norm_num))
  have hp_le : p ≤ next := by
    rw [Fin.le_iff_val_le_val]
    exact Nat.le_succ _
  have href_next : P.referenceLog next u ≤ f := hanti hp_le
  have hgap_next : gapMul * P.referenceLog next u ≤ (jp / 2) * J := by
    calc
      gapMul * P.referenceLog next u ≤ gapMul * f :=
        mul_le_mul_of_nonneg_left href_next hgapMul.le
      _ ≤ (jp / 2) * Real.exp (f / 2) := hgap_f
      _ ≤ (jp / 2) * J := mul_le_mul_of_nonneg_left hExp (div_nonneg hjp.le (by norm_num))
  let Bgap : ℝ := C * Real.exp (-jp * J)
  have hB0 : 0 ≤ Bgap := mul_nonneg hC.le (Real.exp_pos _).le
  have herr_z : G.error.value z.re ≤ 1 := by
    rw [hre]
    exact (le_min_iff.mp herr_u).2
  have herr_η : G.error.value u ≤ η / 2 := (le_min_iff.mp herr_u).1
  have hanti_z : Antitone (fun t : Fin m => P.referenceLog t z.re) := by
    intro i j hij
    rw [hre]
    exact hanti hij
  have hready_z : Bnd.threshold.Ready P z.re := by
    rw [hre]
    exact hready
  have hback : ∀ l : Fin m, next ≤ l →
      ‖(G.determination sign p).background z l -
        (G.determination sign next).background z l‖ ≤ Bgap := by
    intro l _
    have hjoin := Bnd.background_join () sign p hp l z hz hready_z
    rw [E.background_identity sign p l z hz.1,
      E.background_identity sign next l z (collar_inward_next G hp hz).1] at hjoin
    simpa [Bgap, J, hre, FreePath.joinCost] using hjoin
  have hRe := hordered P G sign p hp z Bgap hz hanti_z herr_z hB0 hback
  have hdiff : gapMul * P.referenceLog next z.re - jp * J ≤ -(jp / 2) * J := by
    rw [hre]
    linarith
  have hextra : Real.exp (gapMul * P.referenceLog next z.re) * Bgap ≤
      (η / 2) * J := by
    have hdec := hJ0 J hJ0_le
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hdec
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hJpos.le] at hdec
    have hsmall : Real.exp (-(jp / 2) * J) ≤ ((η / 2) / C) * J := by
      simpa [show -(jp / 2) * J = -(jp / 2 * J) by ring] using hdec
    have hCexp : C * Real.exp (-(jp / 2) * J) ≤ (η / 2) * J := by
      calc
        C * Real.exp (-(jp / 2) * J) ≤ C * (((η / 2) / C) * J) :=
          mul_le_mul_of_nonneg_left hsmall hC.le
        _ = (η / 2) * J := by field_simp
    calc
      Real.exp (gapMul * P.referenceLog next z.re) * Bgap
          = C * Real.exp (gapMul * P.referenceLog next z.re - jp * J) := by
            simp only [Bgap]
            calc
              Real.exp (gapMul * P.referenceLog next z.re) *
                    (C * Real.exp (-jp * J))
                  = C * (Real.exp (gapMul * P.referenceLog next z.re) *
                      Real.exp (-jp * J)) := by ring
              _ = C * Real.exp (gapMul * P.referenceLog next z.re + (-jp * J)) := by
                    rw [← Real.exp_add]
              _ = C * Real.exp (gapMul * P.referenceLog next z.re - jp * J) := by
                    refine congrArg (fun t => C * Real.exp t) ?_
                    ring
      _ ≤ C * Real.exp (-(jp / 2) * J) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiff) hC.le
      _ ≤ (η / 2) * J := hCexp
  have herrJ : G.error.value z.re * J ≤ (η / 2) * J := by
    rw [hre]
    exact mul_le_mul_of_nonneg_right herr_η hJpos.le
  calc
    ((G.determination sign next).scale next z).re
        ≤ G.error.value z.re * P.joinCost p z.re +
            Real.exp (gapMul * P.referenceLog next z.re) * Bgap := hRe
    _ ≤ (η / 2) * J + (η / 2) * J := by
          simp only [hre, J] at herrJ hextra ⊢
          exact add_le_add herrJ hextra
    _ = η * J := by ring

/-- On the collar, once the angular error is at most one percent, the own real
part is at least a quarter of `epsilon` times the join cost. -/
private theorem eventually_collar_quarter_lower (hist : V.History) (p : Fin m) :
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
  have hthin := Hilbert16.ChildIsolation.quarter_collar_is_thin (P.rate p z.re) (G.epsilon p)
    ((G.room sign p).collarWidth z.re) (G.error.value z.re) hrate (G.epsilon_positive p).le
    (G.error.nonnegative z.re) herror hwidth
  have hbase := Hilbert16.ChildIsolation.collar_scale_re_lower G sign p z hz hthin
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

/-- Requested later children are suppressed on the new collar. -/
theorem later_child_terms_decay {p : Fin m} {ell : Space m} (hp : p.val + 1 < m)
    (a : ℝ) (h : V.History) (hzeroth : [] ∈ (V.state h).request.derivatives) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ u in atTop, ∀ sign (b : ℝ), a < b →
      (sign, PacketLabel.child p (prefixCoefficients ell p) b) ∈ (V.state h).request.labels →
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
  let later : Set ℝ :=
    {t | ∃ sign, (sign, PacketLabel.child p α t) ∈ R.labels ∧ a < t}
  have hfin : later.Finite := by
    let emb : later → {x // x ∈ R.labels} := fun t =>
      ⟨(Classical.choose t.property, PacketLabel.child p α t.val),
        (Classical.choose_spec t.property).1⟩
    have hinj : Function.Injective emb := by
      intro t1 t2 hEq
      apply Subtype.ext
      have hchild : PacketLabel.child p α t1.val = PacketLabel.child p α t2.val :=
        congrArg Prod.snd (congrArg Subtype.val hEq)
      exact child_exponent_injective α hchild
    exact Finite.of_injective emb hinj
  by_cases hne : later.Nonempty
  · obtain ⟨bmin, hmin⟩ := hfin.isPWO.exists_minimal hne
    have hbmin_mem : bmin ∈ later := (minimal_mem_iff.mp hmin).1
    obtain ⟨_, _, habmin⟩ := hbmin_mem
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
        eventually_bounds_ready h, eventually_ge_atTop (T.workingAnchor - R.backstep)] with
      u hu_next hu_low hu_ready hstart
    intro sign b hab hlabel z hz hre
    have hbmem : b ∈ later := ⟨sign, hlabel, hab⟩
    have hgap : δ ≤ b - a := by linarith [hbmin_le b hbmem]
    have hab_le : a - b ≤ -δ := by linarith
    rw [child_label_eq_castSucc hp b] at hlabel ⊢
    have hin := collar_inward_next G hp hz
    have hbelow : z ∈ (G.room sign next).belowSide := ⟨hin.1, hin.2.2.le⟩
    have hready_z : Bnd.threshold.Ready P z.re := by
      rw [hre]
      exact hu_ready
    have hraw := Bnd.raw_growth () sign next (Fin.snoc α b) [] hzeroth z
      ⟨⟨hbelow, by rw [hre]; exact hstart, hready_z⟩,
        Or.inl ⟨next, _, rfl, hlabel, hbelow⟩⟩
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
    exact (hne ⟨b, ⟨sign, hlabel, hab⟩⟩).elim

end Hilbert16.Separation
