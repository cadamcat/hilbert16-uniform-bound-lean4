import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.NormalizationJetAgreement
/-!
# Numerical factor transport along agreeing evaluations

Source: 03-separation.tex:174–204; 04-calculus.tex:305–310,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Loss domains agree when the band rooms below their sides agree and the evaluation
domains agree. -/
private theorem numericalRetarget_lossDomain_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (E₁ : PacketEvaluation C T₁) (E₂ : PacketEvaluation C T₂)
    (hdomain : E₂.domain = E₁.domain)
    (hroom : ∀ (sign : Bool) (j : Fin m),
      (T₂.geometry.room sign j).belowSide = (T₁.geometry.room sign j).belowSide)
    (sign : Bool) (α : PacketLabel m) :
    E₂.lossDomain sign α = E₁.lossDomain sign α := by
  unfold PacketEvaluation.lossDomain
  by_cases h : α.1.val < m
  · rw [dite_eq_left h, dite_eq_left h]
    rw [hroom sign ⟨α.1.val, h⟩, congrFun (congrFun hdomain sign) α]
  · rw [dite_eq_right h, dite_eq_right h]
    exact congrFun (congrFun hdomain sign) α

/-- Same core, same band lift and same ambient input give the same normalization jets
on the common band room. -/
private theorem numericalRetarget_normalizationJet
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Q : PacketCore Tag F n b} {S W : PacketRequest m n k b}
    {Ts : PacketTest F n b S} {Tw : PacketTest F n b W}
    (Es : PacketEvaluation Q Ts) (Ew : PacketEvaluation Q Tw)
    (hlift : Ew.lift = Es.lift) (hinput : Tw.input = Ts.input)
    (sign : Bool) (r : NormalizationRequest m) {Ds Dw : Set ℂ}
    (Ns : FormulaEvaluation Es (PacketFormula.normalization sign r.band r.exponent) Ds)
    (Nw : FormulaEvaluation Ew (PacketFormula.normalization sign r.band r.exponent) Dw)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hzs : z ∈ Ds) (hzw : z ∈ Dw) : Nw.jet word z = Ns.jet word z := by
  refine Hilbert16.FramePolynomial.normalizationJet_eq_of_same_logarithm
    Es Ew sign r ?_ ?_ hinput Ns Nw word hzs hzw
  · intro _
    rfl
  · exact congrFun (congrFun hlift sign) r.band

/-- Restrict a fixed numerical factor transport to fewer demands on agreeing
output evaluations of the same core. The same coefficient pair works for the
same fixed data at every numerical level and current join weight.
Source: 03-separation.tex:174–204; 04-calculus.tex:305–310,407–429.

Keep the coefficient pair of hfactor. Restrict labels, words, background uses
and normalizations, copying raw and background jets through the equalities.
The weakened tests have identical geometry, path and input. Identify both
normalization jets using normalizationJet_eq_of_same_logarithm, hlog=rfl and
hlift, at points of their common band room. This includes current joins with
the unchanged weight w and later joins on the normalization's own band room.
No output bounds, source data, event or normalization is chosen in this proof. -/
theorem numericalCrossFactorTransport_retarget
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {O S W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι)
    (hSO : S.Refines O) (hWO : W.Refines O)
    (htS : S.taylorOrder = O.taylorOrder) (htW : W.taylorOrder = O.taylorOrder)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U)
    (Es : ∀ i, PacketEvaluation Q ((A.weaken hSO htS).test i))
    (Us : UniformPacketBounds (A.weaken hSO htS) Es)
    (Ds : FixedSourceLossData (A.weaken hSO htS) Es Us)
    (Ew : ∀ i, PacketEvaluation Q ((A.weaken hWO htW).test i))
    (Uw : UniformPacketBounds (A.weaken hWO htW) Ew)
    (Dw : FixedSourceLossData (A.weaken hWO htW) Ew Uw)
    (hlabels : W.labels ⊆ S.labels)
    (hwords : W.derivatives ⊆ S.derivatives)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (hnorm : W.normalizations ⊆ S.normalizations)
    (hback : W.backstep = S.backstep) (hbackO : S.backstep = O.backstep)
    (hdomain : ∀ i, (Ew i).domain = (Es i).domain)
    (hraw : ∀ i sign α, ((Ew i).raw sign α).jet = ((Es i).raw sign α).jet)
    (hbgdomain : ∀ i, (Ew i).backgroundRawDomain = (Es i).backgroundRawDomain)
    (hbgraw : ∀ i l sign α,
      ((Ew i).backgroundRaw l sign α).jet = ((Es i).backgroundRaw l sign α).jet)
    (hbackground : ∀ i sign j l,
      ((Ew i).background sign j l).jet = ((Es i).background sign j l).jet)
    (hlift : ∀ i, (Ew i).lift = (Es i).lift)
    (hfactor : NumericalCrossFactorTransport U D Us Ds) :
    NumericalCrossFactorTransport U D Uw Dw := by
  -- Shared path, geometry and input of the two weakenings, and the six
  -- provenance equalities `hdomain`, `hraw`, `hbgdomain`, `hbgraw`,
  -- `hbackground`, `hlift`, identify the output data. The coefficient pair
  -- of `hfactor` is kept.
  have hinput : ∀ i, ((A.weaken hWO htW).test i).input =
      ((A.weaken hSO htS).test i).input := fun _ => rfl
  have key : ∀ (T : PacketTest F n b O) (s t : ℝ) (hs : T.geometry.commonStart ≤ s)
      (ht : T.geometry.commonStart ≤ t), s = t →
      T.geometry.restrictStart s hs = T.geometry.restrictStart t ht := by
    intro T s t hs ht h
    subst h
    rfl
  have hgeom : ∀ i, ((A.weaken hWO htW).test i).geometry =
      ((A.weaken hSO htS).test i).geometry :=
    fun i => key (A.test i) _ _ _ _ (by rw [hback])
  have hroom : ∀ i (sign : Bool) (j : Fin m),
      (((A.weaken hWO htW).test i).geometry.room sign j).belowSide =
        (((A.weaken hSO htS).test i).geometry.room sign j).belowSide := fun i sign j => by
    rw [hgeom i]
  have hbase : ∀ i (sign : Bool) (j : Fin m),
      ((A.weaken hSO htS).test i).geometry.room sign j = ((A.test i).geometry.room sign j) :=
    fun i sign j => (A.test i).weaken_room_of_backstep hSO hbackO sign j
  have hbaseW : ∀ i (sign : Bool) (j : Fin m),
      ((A.weaken hWO htW).test i).geometry.room sign j = ((A.test i).geometry.room sign j) :=
    fun i sign j => (A.test i).weaken_room_of_backstep hWO (hback.trans hbackO) sign j
  -- Demands of the smaller request are demands of the larger one on the same geometry.
  have hmainS : ∀ i sign' α z, ((A.weaken hWO htW).test i).MainDemandAt W sign' α z →
      ((A.weaken hSO htS).test i).MainDemandAt S sign' α z := by
    intro i sign' α z h
    rcases h with ⟨j', p, hα, hl, hz⟩ | ⟨v, hv, hn, hs, hl, ho, hz⟩
    · exact Or.inl ⟨j', p, hα, hlabels hl, (A.test i).ownerRegion_weaken_mono hWO hSO hback.le _ _ _ hz⟩
    · exact Or.inr ⟨v, huses v hv, hn, hs, hl, ho, (A.test i).ownerRegion_weaken_mono hWO hSO hback.le _ _ _ hz⟩
  have hlossS : ∀ i sign' α z, ((A.weaken hWO htW).test i).MainLossDemandAt W sign' α z →
      ((A.weaken hSO htS).test i).MainLossDemandAt S sign' α z := by
    intro i sign' α z h
    rcases h with h | ⟨hm, hl⟩
    · exact Or.inl (hmainS i sign' α z h)
    · exact Or.inr ⟨hm, hlabels hl⟩
  have hbgDemS : ∀ i l sign' α z, ((A.weaken hWO htW).test i).BackgroundDemandAt W l sign' α z →
      ((A.weaken hSO htS).test i).BackgroundDemandAt S l sign' α z := by
    intro i l sign' α z h
    obtain ⟨v, hv, hs, hb, hl, ho, hz⟩ := h
    exact ⟨v, huses v hv, hs, hb, hl, ho, (A.test i).ownerRegion_weaken_mono hWO hSO hback.le _ _ _ hz⟩
  unfold NumericalCrossFactorTransport at hfactor ⊢
  obtain ⟨kappa, c0, hkappa, hc0, hcut, hjoin⟩ := hfactor
  refine ⟨kappa, c0, hkappa, hc0, ?_, ?_⟩
  · intro eta c etaS cS hη hc hηS hcS i sign j z cost hzroom hscale hloss
    have hS := hcut eta c etaS cS hη hc hηS hcS i sign j z cost hzroom hscale hloss
    unfold NumericalLossFactorsAt at hS ⊢
    obtain ⟨hrawS, hbgrawS, hbgS, hnormS⟩ := hS
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign' α hα word hword hzloss
      have hlossEq := numericalRetarget_lossDomain_eq (Es i) (Ew i) (hdomain i)
        (hroom i) sign' α
      rw [hlossEq] at hzloss
      rw [hraw i sign' α]
      exact hrawS sign' α (hlossS i sign' α z hα) word (hwords hword) hzloss
    · intro sign' j' α l hreq word hword hdem hzbg
      obtain ⟨u, hu, hsign, hnode, hlabel⟩ := hreq
      have hreqS : RequestedBackgroundLabel S sign' j' α l :=
        ⟨u, huses u hu, hsign, hnode, hlabel⟩
      rw [hbgdomain i] at hzbg
      rw [hbgraw i l sign' ⟨j'.castSucc, α⟩]
      exact hbgrawS sign' j' α l hreqS word (hwords hword) (hbgDemS i l sign' _ z hdem) hzbg
    · intro l word hword
      rw [hbackground i sign j l]
      exact hbgS l word (hwords hword)
    · intro r hr hband word hword
      have hrs : r ∈ S.normalizations := hnorm hr
      have hzs : z ∈ (((A.weaken hSO htS).test i).geometry.room sign r.band).domain := by
        rw [hband, hbase i sign j]
        exact hzroom
      have hzw : z ∈ (((A.weaken hWO htW).test i).geometry.room sign r.band).domain := by
        rw [hband, hbaseW i sign j]
        exact hzroom
      have hjet := numericalRetarget_normalizationJet (Es i) (Ew i) (hlift i) (hinput i)
        sign r (Ds.normalization i sign r hrs) (Dw.normalization i sign r hr)
        word hzs hzw
      rw [hjet]
      exact hnormS r hrs hband word (hwords hword)
  · intro eta c hη hc w i sign j z hJL
    have hS := hjoin eta c hη hc w i sign j z hJL
    unfold NumericalJoinLossFactorsAt at hS ⊢
    obtain ⟨hcurS, hlaterS, hfacS⟩ := hS
    refine ⟨?_, ?_, ?_⟩
    · intro r hr hband word hword hzcol
      have hrs : r ∈ S.normalizations := hnorm hr
      have hzD : z ∈ (((A.weaken hWO htW).test i).geometry.room sign j).domain := hzcol.1
      have hzs : z ∈ (((A.weaken hSO htS).test i).geometry.room sign r.band).domain := by
        rw [hband, ← hgeom i]
        exact hzD
      have hzw : z ∈ (((A.weaken hWO htW).test i).geometry.room sign r.band).domain := by
        rw [hband]
        exact hzD
      have hjet := numericalRetarget_normalizationJet (Es i) (Ew i) (hlift i) (hinput i)
        sign r (Ds.normalization i sign r hrs) (Dw.normalization i sign r hr)
        word hzs hzw
      rw [hjet]
      exact hcurS r hrs hband word (hwords hword) (by rw [← hgeom i]; exact hzcol)
    · intro r hr hlt word hword hzdom
      have hrs : r ∈ S.normalizations := hnorm hr
      have hjet := numericalRetarget_normalizationJet (Es i) (Ew i) (hlift i) (hinput i)
        sign r (Ds.normalization i sign r hrs) (Dw.normalization i sign r hr)
        word (by rw [← hgeom i]; exact hzdom) hzdom
      rw [hjet]
      exact hlaterS r hrs hlt word (hwords hword) (by rw [← hgeom i]; exact hzdom)
    · unfold JoinFactorsBoundedAt at hfacS ⊢
      obtain ⟨hfraw, hfbgraw, hfbg, hfscale⟩ := hfacS
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign' l α hjl hα word hword hz hzE
        rw [hdomain i] at hzE
        rw [hraw i sign' ⟨l.castSucc, α⟩]
        exact hfraw sign' l α hjl (hmainS i sign' _ z hα) word (hwords hword)
          (by rw [← hgeom i]; exact hz) hzE
      · intro sign' l α l' hjl hreq word hword hz hdem hzD
        obtain ⟨u, hu, hsign, hnode, hlabel⟩ := hreq
        have hreqS : RequestedBackgroundLabel S sign' l α l' :=
          ⟨u, huses u hu, hsign, hnode, hlabel⟩
        rw [hbgdomain i] at hzD
        rw [hbgraw i l' sign' ⟨l.castSucc, α⟩]
        exact hfbgraw sign' l α l' hjl hreqS word (hwords hword) (by rw [← hgeom i]; exact hz)
          (hbgDemS i l' sign' _ z hdem) hzD
      · intro sign' l l' hjl word hword hz
        rw [hbackground i sign' l l']
        exact hfbg sign' l l' hjl word (hwords hword) (by rw [← hgeom i]; exact hz)
      · rw [hgeom i]
        exact hfscale

end Hilbert16.FrameMaps
