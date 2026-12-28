import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.TerminalOpenDomain
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.RootTargets.RootEvaluation
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootWidths
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.CoupledFamilyChoice
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootLogarithms
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-!
# Inner-proxy inputs of a recoupled state

The coupled family glued by the seams of a path-supply state has all the
finite-request controls of a quantitative control except its inner proxies:
the request facts are supplied, the geometry facts are those of the state's
controlled family, and the overlap, ownership and cutoff facts come from the
gluing by the seams.
Source: 03-separation.tex:91–112, 174–205, 270–294, 379–411.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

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

/-- Use the actual represented pieces. At the root the common-value
extension of the two lateral jets fixes their overlap.
Source: 03-separation.tex:91–120,270–294. -/
theorem exists_state_inner_inputs (V : PacketPathSupply C D) (h : V.History) {p : Fin m}
    {ell : Space m}
    (B : DifferentiatedPacketBounds (V.state h).family (V.state h).evaluation)
    (σ : StateSeams ((V.state h).family.test ()) B.threshold p)
    (hdominance : 2 + (∑ j, |ell j|) ≤ ((V.state h).family.test ()).geometry.sideWeight)
    (piece : ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation ((V.state h).evaluation ())
      (coupledFormula sign j p ell) ((((V.state h).family.test ()).geometry.room sign j).domain ∩
        ((V.state h).evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hsmooth : ∀ sign j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece sign j hj).jet [])
      ((((V.state h).family.test ()).geometry.room sign j).domain ∩
        ((V.state h).evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hcentral : ∀ sign (hroot : C.firstBand ≤ p), AnalyticOnNhd ℂ
      ((piece sign C.firstBand hroot).jet [])
      ((((V.state h).family.test ()).geometry.room sign C.firstBand).domain ∩
        ((V.state h).evaluation ()).domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩))
    (haligned : ∀ sign (hroot : C.firstBand ≤ p) z,
      z ∈ (((V.state h).family.test ()).geometry.room sign C.firstBand).domain →
      (piece sign C.firstBand hroot).jet [] z =
        Hilbert16.RootTargets.rootValue ((V.state h).evaluation ()) z *
          Hilbert16.PackageProofs.TerminalIsolation.rootCouplingFactor C
            ((V.state h).family.test ()) sign p ell z)
    (J : ∀ sign, PieceJoinErrors (piece sign) B.threshold)
    (Src : ∀ sign, GlueSources ((V.state h).evaluation ()) sign p B.threshold
      (σ.glue sign (pieceJets (piece sign))))
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ (V.state h).request.labels)
    (hjoins : ∀ j, j < p → j ∈ (V.state h).request.retainedJoins)
    (hnorm : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ (V.state h).request.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0)
    (hzeroth : [] ∈ (V.state h).request.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ (V.state h).request.derivatives)
    (htaylor : 2 ≤ (V.state h).request.taylorOrder)
    (hwindow : 0 < p.val → 2 ≤ (V.state h).request.collarWindowConstant)
    (hleading : RootTargets.leadingSideWeight F ≤ (V.state h).request.minimumSideWeight) :
    Nonempty (InnerProxyInputs (familyOfPackets B (fun _ sign =>
      coupledPacketOfSeams σ hdominance (piece sign)
        (fun j hj z hz _ => (B.coverage () z hz.2).1 sign _
          (Or.inl ⟨j, prefixCoefficients ell j, rfl, hraw sign j hj, hz.1⟩))
        (hsmooth sign) (hcentral sign) (J sign)
        (Src sign)))) := by
  let S := V.state h
  let T := S.family.test ()
  have hroot_le : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  obtain ⟨H, hExpr, hReadyBase, hRoomReady⟩ :=
    RootTargets.exists_member_room_ready_threshold S.family () B.threshold B.threshold_expressions
  obtain ⟨Ws, hWs⟩ :=
    RootTargets.exists_side_width_power (F := F) (Bpow := T.geometry.bufferPower) (C := T.geometry.constant)
  obtain ⟨Wc, hWc⟩ := RootTargets.exists_collar_width_power T.geometry
  let packet : ∀ (i : Unit) (sign : Bool), CoupledPacket (S.evaluation i) sign p ell B.threshold :=
    fun _ sign => coupledPacketOfSeams σ hdominance (piece sign)
        (fun j hj z hz _ => (B.coverage () z hz.2).1 sign _
          (Or.inl ⟨j, prefixCoefficients ell j, rfl, hraw sign j hj, hz.1⟩))
        (hsmooth sign) (hcentral sign) (J sign) (Src sign)
  let G := familyOfPackets B packet
  let far : CoupledFarThreshold G := {
    threshold := H
    expressions := hExpr
    packet_ready := fun i u hu => by cases i; exact hReadyBase u hu
  }
  refine ⟨{
    far := far
    raw_labels := hraw
    retained_joins := hjoins
    normalizations := hnorm
    zeroth := hzeroth
    first := hfirst
    polylogPower := S.family.polylogBound
    bufferPower := S.family.bufferBound
    polylog_bound := fun i => by cases i; exact S.family.polylog_bound ()
    buffer_bound := fun i => by cases i; exact S.family.buffer_bound ()
    sideWeight := T.geometry.sideWeight
    side_weight_bound := fun i => by cases i; exact le_rfl
    leading_buffer := fun i r child hfree hlt hpos hzero => by
      cases i
      exact RootTargets.leading_buffer_of_sideWeight F T.geometry
        (hleading.trans T.side_weight_guard) r child hfree hlt hpos hzero
    epsilon := T.geometry.epsilon
    epsilon_positive := T.geometry.epsilon_positive
    epsilon_fixed := fun i j => by cases i; rfl
    second_order := fun i => by
      cases i
      have h1 : 2 ≤ S.request.jetOrder + S.request.taylorOrder :=
        htaylor.trans (Nat.le_add_left _ _)
      exact h1.trans T.geometry_order
    taylor_order := fun _ => htaylor
    widthPower := max Ws Wc
    room_widths := fun i sign j u hstart hready => by
      cases i
      have hroom := far.room_ready () u hstart hready sign j
      have hside := hWs T.geometry le_rfl le_rfl sign j u hroom
      have hcollar := hWc sign j u hroom
      have href : 1 < T.path.referenceLog j u := T.geometry.reference_positive sign j j u hroom
      have hbase : (1 : ℝ) ≤ 1 + T.path.referenceLog j u := by linarith
      have hrate : 0 < T.path.rate j u := T.geometry.rates_positive sign j u hroom
      exact ⟨RootTargets.one_div_reference_antitone hbase hrate (le_max_left _ _) hside,
        RootTargets.one_div_reference_antitone hbase hrate (le_max_right _ _) hcollar⟩
    marginConstant := T.geometry.constant
    marginConstant_positive := T.geometry.constant_positive
    side_margin := fun i sign j u hs hr => by
      cases i
      have hroom := far.room_ready () u hs hr sign j
      exact T.geometry.collar_width_lower sign j u hroom
    collar_upper := fun hp i sign j u hu => by
      cases i
      exact T.geometry.collar_width_quarter sign j u hu
    collar_window := hwindow
    domains_open := fun i sign => by
      cases i
      exact isOpen_coupledDomain _ sign p
    value_overlap := fun i z hz => by
      cases i
      obtain ⟨hT, hF, hzT, hzF⟩ := both_signedHeights_le_good hz
      have hvalT := stateSeams_glue_of_height_le_good σ true (pieceJets (piece true)) hz.1 hT
      have hvalF := stateSeams_glue_of_height_le_good σ false (pieceJets (piece false)) hz.2 hF
      change σ.glue true (pieceJets (piece true)) z = σ.glue false (pieceJets (piece false)) z
      rw [hvalT, hvalF]
      show (pieceJets (piece true) C.firstBand) z = (pieceJets (piece false) C.firstBand) z
      unfold pieceJets
      rw [dite_eq_left hroot_le, dite_eq_left hroot_le]
      rw [haligned true hroot_le z hzT, haligned false hroot_le z hzF]
      have hscale : ∀ l, (((V.state h).family.test ()).geometry.determination true C.firstBand).scale l z =
          (((V.state h).family.test ()).geometry.determination false C.firstBand).scale l z :=
        fun l => congrArg Complex.exp (root_logarithms_eq (S.evaluation ()) hzT hzF l)
      simp only [Hilbert16.PackageProofs.TerminalIsolation.rootCouplingFactor, hscale]
    rate_overlap := fun i l hl z hz => by
      cases i
      obtain ⟨hT, hF, hzT, hzF⟩ := both_signedHeights_le_good hz
      have hrateT := stateSeams_glue_of_height_le_good σ true
        (fun j => (T.geometry.determination true j).scale l) hz.1 hT
      have hrateF := stateSeams_glue_of_height_le_good σ false
        (fun j => (T.geometry.determination false j).scale l) hz.2 hF
      change σ.glue true (fun j => (T.geometry.determination true j).scale l) z =
        σ.glue false (fun j => (T.geometry.determination false j).scale l) z
      rw [hrateT, hrateF]
      exact congrArg Complex.exp (root_logarithms_eq (S.evaluation ()) hzT hzF l)
    central_overlap := fun hp i l hl z hz => by
      cases i
      exact root_logarithms_eq (S.evaluation ()) hz.1 hz.2 l
    source_owned := fun i sign q z hq hz hnz => by
      cases i
      exact (Src sign).source_stops_at_join q z hnz hq
    cutoffLoss := σ.loss
    join_cutoff_smooth := fun i sign j hj z hz => by
      cases i
      have hjm : j.val + 1 < m := by
        have hp' := p.isLt
        change j.val < p.val at hj
        omega
      exact (((σ.rule sign j hj).smooth.contDiffAt
        ((inner_collar_isOpen T.geometry sign j hjm).mem_nhds hz)).of_le
          (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top))
    join_cutoff_loss := fun i sign j hj z hz hr direction hdir => by
      cases i
      exact σ.loss_bound sign j hj z hz (far.packet_ready () z.re hr) direction hdir
    clock_comparison := V.clock_expression h
    gap_comparisons := V.gap_expressions h
    forward_ready := fun _ => CoupledQuantitativeControl.forward_ready_far_of_finite S.family
  }⟩

end Hilbert16.Separation
