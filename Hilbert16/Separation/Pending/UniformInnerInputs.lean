import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GoodCollarMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.RootTargets.RootEvaluation
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootWidths
import Hilbert16.Separation.CoupledFamilyAssembly
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.ForwardReadyClock
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootLogarithms
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# Inner-proxy inputs of a family glued by seams

The family-level coupling of a controlled family of selected histories, glued member by member
by seams with one derivative loss and assembled with common constants, has all the
finite-request controls of a quantitative control over `ℕ` except its inner proxies: request
facts are supplied, geometry facts come from the family's common controls, overlap, ownership and
cutoff facts from the gluing, the forward readiness from the start floor.
Source: 03-separation.tex:91–112,174–205,270–294,379–411,1335–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Proof sketch. Choose a threshold above the bounds threshold using the family's comparison
expressions and ensure it lies beyond every member's room starts. The request hypotheses give the
finite-request fields. Uniform geometry gives the common powers, side weight, epsilon, margin and
collar bounds. On a lateral overlap, opposite signed heights force both seam gluings to equal their
central pieces; root evaluation and logarithm identities then give value and rate agreement.
Source: 03-separation.tex:91–112,174–205,270–294,379–411,1335–1427. -/

private theorem bandRoom_isOpen_domain {sign : Bool} (B : BandRoom sign) :
    IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))

private theorem angularGeometry_collarWidth_eq_good_sub_next_lower {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    (geometry.room sign j).collarWidth u =
      (geometry.room sign j).good u - (geometry.room sign ⟨j.val + 1, hj⟩).lower u := by
  have hpos : 0 < (⟨j.val + 1, hj⟩ : Fin m).val := Nat.succ_pos _
  have henter := geometry.entering_boundary sign ⟨j.val + 1, hj⟩ hpos u hu
  have hprev : (⟨(⟨j.val + 1, hj⟩ : Fin m).val - 1, by omega⟩ : Fin m) = j := by
    ext
    simp
  rw [hprev] at henter
  linarith

private theorem isOpen_coupledDomain_helper {P : FreePath F} (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) :
    IsOpen (coupledDomain geometry sign p) := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  have hU : coupledDomain geometry sign p =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ p),
        {z : ℂ | z ∈ (geometry.room sign j).domain ∧
          (if j < p then signedHeight sign z <
            (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
          else signedHeight sign z < (geometry.room sign p).side z.re)} := by
    ext z
    simp only [coupledDomain, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  rw [hU]
  apply isOpen_biUnion
  intro j _
  by_cases hjp : j < p
  · have hj : j.val + 1 < m := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjp) p.isLt
    have h_eq : {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        (if j < p then signedHeight sign z <
          (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
        else signedHeight sign z < (geometry.room sign p).side z.re)} =
      {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        signedHeight sign z <
          2 * (geometry.room sign j).good z.re -
            (geometry.room sign ⟨j.val + 1, hj⟩).lower z.re} := by
      ext z
      simp only [Set.mem_ofPred_eq, ite_eq_left hjp]
      refine and_congr_right fun hz => ?_
      have hu : geometry.commonStart < z.re := by
        simpa [geometry.common_start sign j] using hz.1
      have hcw := angularGeometry_collarWidth_eq_good_sub_next_lower geometry sign j hj hu
      constructor <;> intro h <;> linarith
    rw [h_eq]
    exact (bandRoom_isOpen_domain (geometry.room sign j)).inter
      (isOpen_lt hheight
        (((continuous_const.mul (geometry.room sign j).continuous_good).sub
          (geometry.room sign ⟨j.val + 1, hj⟩).continuous_lower).comp Complex.continuous_re))
  · have h_eq : {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        (if j < p then signedHeight sign z <
          (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
        else signedHeight sign z < (geometry.room sign p).side z.re)} =
      {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        signedHeight sign z < (geometry.room sign p).side z.re} := by
      ext z
      simp only [Set.mem_ofPred_eq, ite_eq_right hjp]
    rw [h_eq]
    exact (bandRoom_isOpen_domain (geometry.room sign j)).inter
      (isOpen_lt hheight ((geometry.room sign p).continuous_side.comp Complex.continuous_re))

private theorem stateSeams_glue_of_height_le_good {p : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {H : RateThreshold m}
    (σ : StateSeams T H p) (sign : Bool) (v : Fin m → ℂ → ℂ) {z : ℂ}
    (hz : z ∈ coupledDomain T.geometry sign p)
    (hheight : signedHeight sign z ≤ (T.geometry.room sign C.firstBand).good z.re) :
    σ.glue sign v z = v C.firstBand z := by
  rcases coupled_domain_closed_cover T.geometry sign p z hz with
    ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · by_cases hj0 : j.val = 0
    · have hjroot : j = C.firstBand := by
        apply Fin.ext
        rw [hj0, C.firstBand_zero]
      subst hjroot
      have hroot_le : C.firstBand ≤ p := by
        change C.firstBand.val ≤ p.val
        rw [C.firstBand_zero]
        exact Nat.zero_le _
      have hloc := (σ.glue_local sign v).1 C.firstBand hroot_le z hpiece
      exact hloc.eq_of_nhds
    · exfalso
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hprevle : (T.geometry.room sign prev).good z.re +
          (T.geometry.room sign prev).collarWidth z.re ≤ signedHeight sign z := hpiece.2.1 hjpos
      have hstart : T.geometry.commonStart < z.re := by
        simpa only [T.geometry.common_start] using hpiece.1.1
      have h0leprev : C.firstBand ≤ prev := by
        change C.firstBand.val ≤ prev.val
        rw [C.firstBand_zero]
        exact Nat.zero_le _
      rcases eq_or_lt_of_le h0leprev with heq | hlt
      · rw [← heq] at hprevle
        have hs : (T.geometry.room sign C.firstBand).start < z.re := by
          rwa [T.geometry.common_start]
        have hw := (T.geometry.room sign C.firstBand).collar_positive z.re hs
        linarith
      · have hsep := collar_edges_separated T.geometry sign hstart hlt
        have hs : (T.geometry.room sign C.firstBand).start < z.re := by
          rwa [T.geometry.common_start]
        have hw := (T.geometry.room sign C.firstBand).collar_positive z.re hs
        have hprev_start : (T.geometry.room sign prev).start < z.re := by
          rwa [T.geometry.common_start]
        have hw_prev := (T.geometry.room sign prev).collar_positive z.re hprev_start
        linarith
  · by_cases hj0 : j.val = 0
    · have hjroot : j = C.firstBand := by
        apply Fin.ext
        rw [hj0, C.firstBand_zero]
      subst hjroot
      have hloc := (σ.glue_local sign v).2.1 C.firstBand hj z hcollar
      have hleft := σ.left sign C.firstBand hj z hcollar hheight
      have heq := hloc.eq_of_nhds
      rw [heq, hleft]
      ring
    · exfalso
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      obtain ⟨hlow, _⟩ := abs_lt.mp hcollar.2
      have hstart : T.geometry.commonStart < z.re := by
        simpa only [T.geometry.common_start] using hcollar.1.1
      have h0lt : C.firstBand < j := by
        change C.firstBand.val < j.val
        rw [C.firstBand_zero]
        exact hjpos
      have hsep := collar_edges_separated T.geometry sign hstart h0lt
      have hs : (T.geometry.room sign C.firstBand).start < z.re := by
        rwa [T.geometry.common_start]
      have hw := (T.geometry.room sign C.firstBand).collar_positive z.re hs
      linarith

private theorem both_signedHeights_le_good {p : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {z : ℂ} (hz : z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) :
    signedHeight true z ≤ (T.geometry.room true C.firstBand).good z.re ∧
    signedHeight false z ≤ (T.geometry.room false C.firstBand).good z.re ∧
    z ∈ (T.geometry.room true C.firstBand).domain ∧
    z ∈ (T.geometry.room false C.firstBand).domain := by
  have hflip : signedHeight false z = -signedHeight true z := by
    simp [signedHeight, lateralSign]
  have hsum : signedHeight true z + signedHeight false z = 0 := by
    rw [hflip]
    ring
  have hcases : signedHeight true z ≤ 0 ∨ signedHeight false z ≤ 0 := by
    by_cases h : signedHeight true z ≤ 0
    · exact Or.inl h
    · right
      have hpos : 0 < signedHeight true z := lt_of_not_ge h
      linarith
  have hside (s : Bool) (hneg : signedHeight s z ≤ 0)
      (hz_s : z ∈ coupledDomain T.geometry s p)
      (hz_opp : z ∈ coupledDomain T.geometry (!s) p) :
      signedHeight s z ≤ (T.geometry.room s C.firstBand).good z.re ∧
      signedHeight (!s) z ≤ (T.geometry.room (!s) C.firstBand).good z.re ∧
      z ∈ (T.geometry.room s C.firstBand).domain ∧
      z ∈ (T.geometry.room (!s) C.firstBand).domain := by
    obtain ⟨j, hjp, hzj, hstop⟩ := hz_s
    have hj0 : j.val = 0 := by
      by_contra hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      have hpos := signedHeight_positive_of_nonroot T.geometry hjpos hzj
      linarith
    have hjroot : j = C.firstBand := by
      apply Fin.ext
      rw [hj0, C.firstBand_zero]
    have hz_s_dom : z ∈ (T.geometry.room s C.firstBand).domain := by
      rwa [← hjroot]
    have hstart : T.geometry.commonStart < z.re := by
      simpa only [T.geometry.common_start] using hz_s_dom.1
    have hs_start : (T.geometry.room s C.firstBand).start < z.re := by
      rwa [T.geometry.common_start]
    have hgood_pos : 0 < (T.geometry.room s C.firstBand).good z.re :=
      (T.geometry.room s C.firstBand).collar_small z.re hs_start |>.1
    have hs_le : signedHeight s z ≤ (T.geometry.room s C.firstBand).good z.re :=
      hneg.trans hgood_pos.le
    have hflip_s : signedHeight (!s) z = -signedHeight s z := by
      cases s <;> simp [signedHeight, lateralSign]
    have hlower_bound : (T.geometry.room s C.firstBand).lower z.re < signedHeight s z :=
      hz_s_dom.2.1
    have hopp_height_lt : signedHeight (!s) z < -(T.geometry.room s C.firstBand).lower z.re := by
      rw [hflip_s]
      linarith
    have hfirst_low := T.geometry.first_lower C.firstBand C.firstBand_zero s z.re hstart
    have hopp_le : signedHeight (!s) z ≤ (T.geometry.room (!s) C.firstBand).good z.re :=
      (hopp_height_lt.trans_le hfirst_low).le
    have hopp_start : (T.geometry.room (!s) C.firstBand).start < z.re := by
      rwa [T.geometry.common_start]
    have hroot_ray := T.geometry.root_ray C.firstBand C.firstBand_zero (!s) z.re hopp_start
    have hlower_opp : (T.geometry.room (!s) C.firstBand).lower z.re < 0 := by
      simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] using hroot_ray.2.1
    have hopp_height_nonneg : 0 ≤ signedHeight (!s) z := by
      rw [hflip_s]
      linarith
    have hopp_ordered := (T.geometry.room (!s) C.firstBand).ordered z.re hopp_start
    have hw_opp := (T.geometry.room (!s) C.firstBand).collar_positive z.re hopp_start
    have hsw_opp := (T.geometry.room (!s) C.firstBand).side_positive z.re hopp_start
    have hz_opp_dom : z ∈ (T.geometry.room (!s) C.firstBand).domain := by
      refine ⟨hopp_start, hlower_opp.trans_le hopp_height_nonneg, ?_⟩
      exact (hopp_height_lt.trans_le hfirst_low).trans (by linarith [hopp_ordered.2.1, hopp_ordered.2.2, hw_opp, hsw_opp])
    exact ⟨hs_le, hopp_le, hz_s_dom, hz_opp_dom⟩
  cases hcases with
  | inl hT =>
    exact hside true hT hz.1 hz.2
  | inr hF =>
    have ⟨hF_le, hT_le, hzF_dom, hzT_dom⟩ := hside false hF hz.2 hz.1
    exact ⟨hT_le, hF_le, hzT_dom, hzF_dom⟩

private theorem coupledPiece_root_jet_value {p : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign C.firstBand p ell)
      (T.geometry.room sign C.firstBand).domain)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign C.firstBand).domain) :
    V.jet [] z = (E.raw sign (PacketLabel.root m)).jet [] z *
      Complex.exp (∑ i, Complex.ofReal
        (if C.firstBand ≤ i ∧ i < p then ell i else (0 : ℝ)) *
        Complex.exp ((T.geometry.determination sign C.firstBand).logarithm i z)) := by
  have hlabel : (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) =
      PacketLabel.root m :=
    Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell
  have hrawdomLabel : (T.geometry.room sign C.firstBand).domain ⊆
      E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ := by
    have h := V.atom_domains
      (PacketAtom.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
      (by rw [Hilbert16.RootTargets.coupledFormula_atoms]; simp)
    simpa only [PacketAtom.domain] using h
  obtain ⟨W, v, -, hzin, hrep, -, hjet⟩ := V.local_formula z hz
  have hrawval : v (PacketAtom.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
      (T.input z) =
      (E.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).jet [] z := by
    obtain ⟨rraw, htagr, hWraw, heqr⟩ :=
      hrep (PacketAtom.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
        (by rw [Hilbert16.RootTargets.coupledFormula_atoms]; simp)
    simp only [PacketAtom.function, PacketAtom.evaluation] at htagr hWraw heqr
    obtain ⟨W', r', hW'open, hwW', htag', hloc'⟩ :=
      LiftedEvaluation.locally_represented
        (E.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩) z
        (hrawdomLabel hz)
    have hvin : T.input z ∈
        (C.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).domain rraw :=
      hWraw hzin
    have hin' : T.input z ∈
        (C.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).domain r' :=
      (hloc' z ⟨hwW', hrawdomLabel hz⟩).1
    have hov := (C.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩).overlap
      rraw r' (htagr.trans htag'.symm) ⟨hvin, hin'⟩
    exact (heqr hzin).trans
      (hov.trans ((hloc' z ⟨hwW', hrawdomLabel hz⟩).2 []).symm)
  have hlogval : ∀ i : Fin m,
      v (PacketAtom.logarithm sign C.firstBand i) (T.input z) =
        (T.geometry.determination sign C.firstBand).logarithm i z := by
    intro i
    obtain ⟨rlog, htagl, hWlog, heql⟩ :=
      hrep (PacketAtom.logarithm sign C.firstBand i)
        (by
          rw [Hilbert16.RootTargets.coupledFormula_atoms, List.mem_cons]
          refine Or.inr ?_
          rw [List.mem_flatten]
          exact ⟨[PacketAtom.logarithm sign C.firstBand i], by
            simp [List.mem_ofFn], by simp⟩)
    simp only [PacketAtom.function, PacketAtom.evaluation] at htagl hWlog heql
    obtain ⟨W'', r'', hW''open, hwW'', htag'', hloc''⟩ :=
      (E.logarithm sign C.firstBand i).locally_represented z hz
    have hvin : T.input z ∈ (C.logarithm sign C.firstBand i).domain rlog := hWlog hzin
    have hin'' : T.input z ∈ (C.logarithm sign C.firstBand i).domain r'' :=
      (hloc'' z ⟨hwW'', hz⟩).1
    have hov := (C.logarithm sign C.firstBand i).overlap rlog r''
      (htagl.trans htag''.symm) ⟨hvin, hin''⟩
    rw [← E.logarithm_identity sign C.firstBand i z hz]
    exact (heql hzin).trans
      (hov.trans ((hloc'' z ⟨hwW'', hz⟩).2 []).symm)
  have h0 : V.jet [] z = (coupledFormula sign C.firstBand p ell).eval v (T.input z) := by
    simpa only [complexIndependentJet] using hjet []
  rw [h0]
  unfold coupledFormula
  simp only [PacketFormula.eval, Hilbert16.PacketCalculus.normalization_eval]
  rw [hrawval, hlabel]
  simp only [hlogval]

private theorem coupledPiece_root_jet_eq {p : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula true C.firstBand p ell)
      (T.geometry.room true C.firstBand).domain)
    (V' : FormulaEvaluation E (coupledFormula false C.firstBand p ell)
      (T.geometry.room false C.firstBand).domain)
    {z : ℂ} (hz : z ∈ (T.geometry.room true C.firstBand).domain)
    (hz' : z ∈ (T.geometry.room false C.firstBand).domain) :
    V.jet [] z = V'.jet [] z := by
  rw [coupledPiece_root_jet_value E true ell V hz,
      coupledPiece_root_jet_value E false ell V' hz']
  have hlabel : (⟨C.firstBand.castSucc, prefixCoefficients (0 : Space m) C.firstBand⟩ : PacketLabel m) =
      PacketLabel.root m :=
    Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero (0 : Space m)
  have hleft : (E.raw true (PacketLabel.root m)).lift = E.lift true C.firstBand := by
    rw [← hlabel]
    exact E.raw_lift true C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  have hright : (E.raw false (PacketLabel.root m)).lift = E.lift false C.firstBand := by
    rw [← hlabel]
    exact E.raw_lift false C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  have hrawdomLabel : ∀ sign, (T.geometry.room sign C.firstBand).domain ⊆
      E.domain sign (PacketLabel.root m) := by
    intro sign
    have hlabel' : (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) =
        PacketLabel.root m :=
      Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell
    cases sign
    · have h := V'.atom_domains
        (PacketAtom.raw false ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
        (by rw [Hilbert16.RootTargets.coupledFormula_atoms]; simp)
      rw [hlabel'] at h
      exact h
    · have h := V.atom_domains
        (PacketAtom.raw true ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
        (by rw [Hilbert16.RootTargets.coupledFormula_atoms]; simp)
      rw [hlabel'] at h
      exact h
  have hraw_eq := root_evaluations_eq C.toPacketAtlas
    (E.raw true (PacketLabel.root m)) (E.raw false (PacketLabel.root m))
    (hleft.trans (E.root_lifts.trans hright.symm)) (hrawdomLabel true hz) (hrawdomLabel false hz')
  have hlogs_eq : ∀ i : Fin m,
      (T.geometry.determination true C.firstBand).logarithm i z =
        (T.geometry.determination false C.firstBand).logarithm i z :=
    fun i => root_logarithms_eq E hz hz' i
  have hsum_eq : (∑ i, Complex.ofReal (if C.firstBand ≤ i ∧ i < p then ell i else (0 : ℝ)) *
        Complex.exp ((T.geometry.determination true C.firstBand).logarithm i z)) =
      (∑ i, Complex.ofReal (if C.firstBand ≤ i ∧ i < p then ell i else (0 : ℝ)) *
        Complex.exp ((T.geometry.determination false C.firstBand).logarithm i z)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hlogs_eq i]
  rw [hraw_eq, hsum_eq]

private def pairMaxFold {α : Type} (l : List (α × ℝ)) (a : ℝ) : ℝ :=
  l.foldl (fun b e => max b e.2) a

private theorem pairMaxFold_seed_le {α : Type} (l : List (α × ℝ)) (a : ℝ) :
    a ≤ pairMaxFold l a := by
  induction l generalizing a with
  | nil => simp [pairMaxFold]
  | cons e es ih =>
    change a ≤ pairMaxFold es (max a e.2)
    exact (le_max_left _ _).trans (ih _)

private theorem pairMaxFold_mono {α : Type} (l : List (α × ℝ)) {a b : ℝ}
    (hab : a ≤ b) : pairMaxFold l a ≤ pairMaxFold l b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons e es ih =>
    change pairMaxFold es (max a e.2) ≤ pairMaxFold es (max b e.2)
    apply ih
    exact max_le_max hab le_rfl

private theorem mem_le_pairMaxFold {α : Type} (l : List (α × ℝ))
    {e : α × ℝ} (he : e ∈ l) : e.2 ≤ pairMaxFold l 0 := by
  induction l with
  | nil => simp at he
  | cons a t ih =>
    rcases List.mem_cons.mp he with heq | htail
    · subst e
      change a.2 ≤ pairMaxFold t (max 0 a.2)
      exact (le_max_right _ _).trans (pairMaxFold_seed_le t _)
    · change e.2 ≤ pairMaxFold t (max 0 a.2)
      exact (ih htail).trans (pairMaxFold_mono t (le_max_left _ _))

private theorem forward_ready_of_floor_clock_local {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ) (forward : A.UniformClockFreeThresholds)
    (clock_split : ∀ e ∈ A.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (floor : ∀ᶠ q in atTop,
      (A.test q).workingAnchor - R.backstep - 2 ≤ (A.test q).geometry.commonStart)
    (H : RateThreshold m) (hgate : familyGate A H) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ q u, (A.test q).geometry.commonStart + s ≤ u →
      H.Ready (A.test q).path u := by
  classical
  let Hfree : RateThreshold m :=
    ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hHfree : Hfree.ClockFree := by
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have hgateFree : familyGate A Hfree := by
    intro e he
    exact hgate e (List.mem_filter.mp he).1
  obtain ⟨N₁, hN₁⟩ := forward Hfree hHfree hgateFree (R.backstep + 1) le_rfl
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 floor
  have hsingle : ∀ q : ℕ, ∃ T : ℝ, ∀ u : ℝ,
      T ≤ u → H.Ready (A.test q).path u := by
    intro q
    have hready : ∀ᶠ u : ℝ in atTop, H.Ready (A.test q).path u := by
      change ∀ᶠ u : ℝ in atTop,
        ∀ e ∈ H.comparisons, e.2 ≤ e.1.eval (A.test q).path u
      apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hexpr⟩ := hgate e he
      have hb := (A.comparisons_diverge q t ht).eventually (eventually_ge_atTop e.2)
      rwa [← hexpr] at hb
    exact Filter.eventually_atTop.1 hready
  choose T hT using hsingle
  let maxBound : ℝ := pairMaxFold H.comparisons 0
  have hmaxBound : ∀ e ∈ H.comparisons, e.2 ≤ maxBound := by
    intro e he
    exact mem_le_pairMaxFold H.comparisons he
  let s : ℝ := max (R.backstep + 2 + maxBound)
    (1 + ∑ q ∈ Finset.range (max N₁ N₂),
      max 0 (T q - (A.test q).geometry.commonStart))
  have hsum_nonneg : 0 ≤ ∑ q ∈ Finset.range (max N₁ N₂),
      max 0 (T q - (A.test q).geometry.commonStart) :=
    Finset.sum_nonneg fun q _ => le_max_left 0 _
  have hs_pos : 0 ≤ s := by
    dsimp only [s]
    exact (by linarith : 0 ≤ 1 +
      ∑ q ∈ Finset.range (max N₁ N₂),
        max 0 (T q - (A.test q).geometry.commonStart)).trans (le_max_right _ _)
  have hs_one : 1 ≤ s := by
    dsimp only [s]
    exact (by linarith : 1 ≤ 1 +
      ∑ q ∈ Finset.range (max N₁ N₂),
        max 0 (T q - (A.test q).geometry.commonStart)).trans (le_max_right _ _)
  have hs_clock : R.backstep + 2 + maxBound ≤ s := le_max_left _ _
  refine ⟨s, hs_pos, ?_⟩
  intro q u hu
  by_cases hq : q < max N₁ N₂
  · have hmem : q ∈ Finset.range (max N₁ N₂) := Finset.mem_range.mpr hq
    have hterm : max 0 (T q - (A.test q).geometry.commonStart) ≤
        ∑ r ∈ Finset.range (max N₁ N₂),
          max 0 (T r - (A.test r).geometry.commonStart) :=
      Finset.single_le_sum
        (f := fun r => max 0 (T r - (A.test r).geometry.commonStart))
        (fun r _ => le_max_left 0 _) hmem
    have hdiff : T q - (A.test q).geometry.commonStart ≤ s := by
      calc
        T q - (A.test q).geometry.commonStart ≤
            max 0 (T q - (A.test q).geometry.commonStart) := le_max_right _ _
        _ ≤ ∑ r ∈ Finset.range (max N₁ N₂),
            max 0 (T r - (A.test r).geometry.commonStart) := hterm
        _ ≤ 1 + ∑ r ∈ Finset.range (max N₁ N₂),
            max 0 (T r - (A.test r).geometry.commonStart) := by linarith
        _ ≤ s := le_max_right _ _
    have hTs : T q ≤ (A.test q).geometry.commonStart + s := by linarith
    exact hT q u (hTs.trans hu)
  · have hNq : max N₁ N₂ ≤ q := Nat.le_of_not_lt hq
    have hq₁ : N₁ ≤ q := (le_max_left N₁ N₂).trans hNq
    have hq₂ : N₂ ≤ q := (le_max_right N₁ N₂).trans hNq
    have hfloor := hN₂ q hq₂
    have huFree : (A.test q).workingAnchor - (R.backstep + 1) ≤ u := by
      linarith [hs_one]
    have hreadyFree := hN₁ q hq₁ u huFree
    change ∀ e ∈ H.comparisons, e.2 ≤ e.1.eval (A.test q).path u
    intro e he
    obtain ⟨t, ht, heq⟩ := hgate e he
    rcases clock_split t ht with hfree | htEq
    · have hfreeE : e.1.ClockFree := by simpa [heq] using hfree
      exact hreadyFree e (List.mem_filter.mpr ⟨he, by simpa using hfreeE⟩)
    · have hanchorBound : (A.test q).path.anchor + maxBound ≤ u := by
        have hworkingBound : (A.test q).workingAnchor + maxBound ≤ u := by
          linarith [hfloor, hu, hs_clock]
        linarith [hworkingBound, (A.test q).working_anchor_after_tuning]
      have heBound : e.2 ≤ maxBound := hmaxBound e he
      have hclock : e.2 ≤ u - (A.test q).path.anchor := by linarith
      have heqClock : e.1 = RateExpression.sinceAnchor := heq.trans htEq
      simpa [heqClock, RateExpression.eval] using hclock

/-- The inner-proxy inputs of the family-level coupling glued by seams, for a family that lists the
anchor clock and whose working anchors lie within one offset after its path anchors.
Source: 03-separation.tex:91–112,174–205,270–294,379–411,1335–1427. -/
theorem exists_uniform_inner_inputs {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (floor : S.StartFloor)
    (B : DifferentiatedPacketBounds S.family S.evaluation) {p : Fin m} {ell : Space m}
    (L : VanishingModulus) (σ : ∀ q, StateSeams (S.family.test q) B.threshold p)
    (hσ : ∀ q, (σ q).loss = L)
    (hdominance : ∀ q, 2 + (∑ j, |ell j|) ≤ (S.family.test q).geometry.sideWeight)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S.evaluation q)
      (coupledFormula sign j p ell) (((S.family.test q).geometry.room sign j).domain ∩
        (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hsmooth : ∀ q sign j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
      (((S.family.test q).geometry.room sign j).domain ∩
        (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hcentral : ∀ q sign (hroot : C.firstBand ≤ p), AnalyticOnNhd ℂ
      ((piece q sign C.firstBand hroot).jet [])
      (((S.family.test q).geometry.room sign C.firstBand).domain ∩
        (S.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩))
    (hdomain : ∀ q sign (j : Fin m), j ≤ p → ∀ z ∈ (S.family.test q).admittedRegion B.threshold sign j .band,
      (j < p → signedHeight sign z < ((S.family.test q).geometry.room sign j).good z.re +
        ((S.family.test q).geometry.room sign j).collarWidth z.re) →
      z ∈ (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (aligned : ∀ q sign (hr : C.firstBand ≤ p) z,
      z ∈ ((S.family.test q).geometry.room sign C.firstBand).domain →
      (piece q sign C.firstBand hr).jet [] z =
        Hilbert16.RootTargets.rootValue (S.evaluation q) z *
          Hilbert16.PackageProofs.TerminalIsolation.rootCouplingFactor C (S.family.test q) sign p ell z)
    (J : ∀ q sign, PieceJoinErrors (piece q sign) B.threshold)
    (Src : ∀ q sign, GlueSources (S.evaluation q) sign p B.threshold
      ((σ q).glue sign (pieceJets (piece q sign))))
    (N : ℕ) (c K : ℝ) (hc : 0 < c) (hK : 0 < K)
    (hcount : ∀ q sign, (Src q sign).sourceCount ≤ N)
    (hsrc : ∀ q sign i, sourceWithin ((Src q sign).source i) c K)
    (hjoinK : ∀ q sign, (J q sign).joinConstant ≤ K)
    (hjoinc : ∀ q sign, c ≤ (J q sign).joinPrecision)
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hjoins : ∀ j, j < p → j ∈ R.retainedJoins)
    (hnorm : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0)
    (hzeroth : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (htaylor : 2 ≤ R.taylorOrder)
    (hwindow : 0 < p.val → 2 ≤ R.collarWindowConstant)
    (hleading : RootTargets.leadingSideWeight F ≤ R.minimumSideWeight)
    (hclock : ∃ t ∈ S.family.threshold.comparisons,
      t.1 = RateExpression.sinceAnchor)
    (hoffset : ∃ M : ℝ, ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M) :
    Nonempty (InnerProxyInputs (coupledFamilyOfPackets B
      (fun q sign => coupledPacketOfSeams (σ q) (hdominance q) (piece q sign) (hdomain q sign) (hsmooth q sign)
        (hcentral q sign) (J q sign) (Src q sign))
      N c K hc hK hcount (fun q sign i => (hsrc q sign i).1)
      (fun q sign i => (hsrc q sign i).2.1) (fun q sign i => (hsrc q sign i).2.2)
      hjoinc hjoinK)) := by
  classical
  -- The anchor clock and the anchor offset, as in `exists_family_first_band_uniform`.
  obtain ⟨Moff, hMoff⟩ := hoffset
  obtain ⟨tc, htc, htc_eq⟩ := hclock
  have hroot_le : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  -- Only the clock-free comparisons of the family are raised into the far threshold: a far
  -- threshold is one in the rate and gap inequalities (04-calculus.tex:59–68).
  let level : ℝ := max (Real.exp (S.geometry.start + 1)) Moff
  let H : RateThreshold m := ⟨B.threshold.comparisons ++
    (S.family.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 level))⟩
  have hexpr : ∀ e ∈ H.comparisons,
      ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, (List.mem_filter.mp ht).1, rfl⟩
  have hready : ∀ i u, H.Ready (S.family.test i).path u →
      B.threshold.Ready (S.family.test i).path u :=
    fun _ _ hu e he => hu e (List.mem_append_left _ he)
  let far : CoupledFarThreshold (coupledFamilyOfPackets B
      (fun q sign => coupledPacketOfSeams (σ q) (hdominance q) (piece q sign) (hdomain q sign) (hsmooth q sign)
        (hcentral q sign) (J q sign) (Src q sign))
      N c K hc hK hcount (fun q sign i => (hsrc q sign i).1)
      (fun q sign i => (hsrc q sign i).2.1) (fun q sign i => (hsrc q sign i).2.2)
      hjoinc hjoinK) := {
    threshold := H
    expressions := hexpr
    packet_ready := hready
  }
  let ε0 : ℝ := (Finset.univ : Finset (Fin m)).inf'
    ⟨C.firstBand, Finset.mem_univ _⟩ S.geometry.epsilon
  have hεpos : 0 < ε0 :=
    (Finset.lt_inf'_iff _).mpr fun j _hj => S.geometry.epsilon_positive j
  have hsidePower := Hilbert16.RootTargets.exists_side_width_power (F := F)
    (Bpow := S.geometry.bufferPower) (C := S.family.commonBound)
  let Ws : ℕ := Classical.choose hsidePower
  have hWs : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ S.family.commonBound →
      G.bufferPower ≤ S.geometry.bufferPower →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Ws * P.rate j u) ≤
          (G.room sign j).sideWidth u :=
    Classical.choose_spec hsidePower
  have hcollarPower := Hilbert16.RootTargets.exists_collar_width_power_uniform (F := F)
    (C := S.family.commonBound) (ε0 := ε0) (Ppow := S.geometry.polylogPower)
    S.family.commonBound_positive hεpos
  let Wc : ℕ := Classical.choose hcollarPower
  have hWc : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ S.family.commonBound →
      G.polylogPower ≤ S.geometry.polylogPower →
      (∀ j, ε0 ≤ G.epsilon j) →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Wc * P.rate j u) ≤
          (G.room sign j).collarWidth u :=
    Classical.choose_spec hcollarPower
  refine ⟨{
    far := far
    raw_labels := hraw
    retained_joins := hjoins
    normalizations := hnorm
    zeroth := hzeroth
    first := hfirst
    polylogPower := S.geometry.polylogPower
    bufferPower := S.geometry.bufferPower
    polylog_bound := S.geometry.polylog_bound
    buffer_bound := S.geometry.buffer_bound
    sideWeight := S.geometry.sideWeight
    side_weight_bound := S.geometry.side_weight_bound
    leading_buffer := fun i r child hfree hlt hpos hzero =>
      Hilbert16.RootTargets.leading_buffer_of_sideWeight F
        (S.family.test i).geometry
        (hleading.trans (S.family.test i).side_weight_guard)
        r child hfree hlt hpos hzero
    epsilon := S.geometry.epsilon
    epsilon_positive := S.geometry.epsilon_positive
    epsilon_fixed := S.geometry.epsilon_fixed
    second_order := fun i => by
      have h1 : 2 ≤ R.jetOrder + R.taylorOrder :=
        htaylor.trans (Nat.le_add_left _ _)
      exact h1.trans (S.family.test i).geometry_order
    taylor_order := fun _ => htaylor
    widthPower := max Ws Wc
    room_widths := by
      intro i sign j u hstart hreadyU
      have hstartRoom := far.room_ready i u hstart hreadyU sign j
      have hside := hWs (S.family.test i).geometry (S.family.geometry_bound i)
        (S.geometry.buffer_bound i) sign j u hstartRoom
      have hεle : ∀ j', ε0 ≤ (S.family.test i).geometry.epsilon j' := by
        intro j'
        rw [S.geometry.epsilon_fixed i j']
        exact Finset.inf'_le S.geometry.epsilon (Finset.mem_univ j')
      have hcollar := hWc (S.family.test i).geometry (S.family.geometry_bound i)
        (S.geometry.polylog_bound i) hεle sign j u hstartRoom
      have href : 1 < (S.family.test i).path.referenceLog j u :=
        (S.family.test i).geometry.reference_positive sign j j u hstartRoom
      have hbase : (1 : ℝ) ≤ 1 + (S.family.test i).path.referenceLog j u := by linarith
      have hrate : 0 < (S.family.test i).path.rate j u :=
        (S.family.test i).geometry.rates_positive sign j u hstartRoom
      exact ⟨Hilbert16.RootTargets.one_div_reference_antitone (P := (S.family.test i).path) hbase hrate
          (le_max_left _ _) hside,
        Hilbert16.RootTargets.one_div_reference_antitone (P := (S.family.test i).path) hbase hrate
          (le_max_right _ _) hcollar⟩
    marginConstant := S.family.commonBound
    marginConstant_positive := S.family.commonBound_positive
    side_margin := by
      intro i sign j u hstart hreadyU
      exact controlled_good_collar_margin S.family S.geometry.epsilon
        S.geometry.epsilon_fixed i sign j u (far.room_ready i u hstart hreadyU sign j)
    collar_upper := fun _hp i sign j u hu => by
      rw [← S.geometry.epsilon_fixed i j]
      exact (S.family.test i).geometry.collar_width_quarter sign j u hu
    collar_window := hwindow
    domains_open := fun i sign => isOpen_coupledDomain_helper (S.family.test i).geometry sign p
    value_overlap := by
      intro i z hz
      obtain ⟨hT, hF, hzT, hzF⟩ := both_signedHeights_le_good hz
      have hvalT := stateSeams_glue_of_height_le_good (σ i) true
        (pieceJets (piece i true)) hz.1 hT
      have hvalF := stateSeams_glue_of_height_le_good (σ i) false
        (pieceJets (piece i false)) hz.2 hF
      change (σ i).glue true (pieceJets (piece i true)) z =
        (σ i).glue false (pieceJets (piece i false)) z
      rw [hvalT, hvalF]
      show (pieceJets (piece i true) C.firstBand) z =
        (pieceJets (piece i false) C.firstBand) z
      unfold pieceJets
      rw [dite_eq_left hroot_le, dite_eq_left hroot_le]
      rw [aligned i true hroot_le z hzT, aligned i false hroot_le z hzF]
      unfold Hilbert16.PackageProofs.TerminalIsolation.rootCouplingFactor
      simp only [BandDetermination.scale, root_logarithms_eq (S.evaluation i) hzT hzF]
    rate_overlap := by
      intro i l hl z hz
      obtain ⟨hT, hF, hzT, hzF⟩ := both_signedHeights_le_good hz
      have hrateT := stateSeams_glue_of_height_le_good (σ i) true
        (fun j => ((S.family.test i).geometry.determination true j).scale l) hz.1 hT
      have hrateF := stateSeams_glue_of_height_le_good (σ i) false
        (fun j => ((S.family.test i).geometry.determination false j).scale l) hz.2 hF
      change (σ i).glue true
          (fun j => ((S.family.test i).geometry.determination true j).scale l) z =
        (σ i).glue false
          (fun j => ((S.family.test i).geometry.determination false j).scale l) z
      rw [hrateT, hrateF]
      exact congrArg Complex.exp (root_logarithms_eq (S.evaluation i) hzT hzF l)
    central_overlap := fun _hp i l _hl z hz => root_logarithms_eq (S.evaluation i) hz.1 hz.2 l
    source_owned := fun i sign q z hband _hz hnz =>
      (Src i sign).source_stops_at_join q z hnz hband
    cutoffLoss := L
    join_cutoff_smooth := by
      intro i sign j hj z hz
      have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
      have hopen := (inner_collar_isOpen (S.family.test i).geometry sign j hjnext).mem_nhds hz
      have hsmooth_cutoff := ((σ i).rule sign j hj).smooth.contDiffAt hopen
      exact hsmooth_cutoff.of_le (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    join_cutoff_loss := by
      intro i sign j hj z hz hreadyU direction hdir
      have hreadyPacket := far.packet_ready i z.re hreadyU
      have hbound := (σ i).loss_bound sign j hj z hz hreadyPacket direction hdir
      rw [hσ i] at hbound
      exact hbound
    clock_comparison := by
      obtain ⟨t, ht, hexpr'⟩ := S.family.logarithm_comparisons ⟨m - 1, by have hp := p.isLt; omega⟩
      exact ⟨t, ht, hexpr'⟩
    gap_comparisons := fun j l hjl => S.family.gap_comparisons j l hjl
    forward_ready := fun _hp H hgate =>
      CoupledQuantitativeControl.forward_ready_of_clock_split S.family S.forward S.clock_split H hgate
  }⟩

end Hilbert16.Separation
