import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Derivative raw evaluations on the family's actual backward interval

Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Use the finite formulas of the guarded request, with the longer
interval paid for by the family. Source: 03-separation.tex:91–112,1380–1392
and 04-calculus.tex:46–77,291–313. -/
def derivativeWindow (R O : PacketRequest m n k b) : PacketRequest m n k b :=
  { guardedPart R with backstep := O.backstep, backstep_positive := O.backstep_positive }

/-- Both finite requests can be evaluated on the same extended interval.
Source: 04-calculus.tex:46–77,95–109,288–313. -/
theorem derivativeWindow_growth {L R : PacketRequest m n k b} (O : PacketRequest m n k b)
    (h : L.GrowthExtension R) : (derivativeWindow L O).GrowthExtension (derivativeWindow R O) := by
  obtain ⟨⟨a,b,c,d,e,f,g,h,i,j,_,l,r,t⟩,h1,h2,h3,h4,h5,h6,_,h8,h9,h10⟩ :=
    guardedPart_growthExtension h
  exact ⟨⟨a,b,c,d,e,f,g,h,i,j,le_rfl,l,r,t⟩,h1,h2,h3,h4,h5,h6,rfl,h8,h9,h10⟩

/-- An actual occurrence survives the filter at its owner.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,291–313. -/
theorem derivativeWindow_used {W L : PacketRequest m n k b} (O : PacketRequest m n k b)
    {T : PacketTest F n b W} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (used : T.MainDemandAt L sign α z) : T.MainDemandAt (derivativeWindow L O) sign α z := by
  classical
  rcases used with ⟨j, p, eq, listed, hz⟩ | ⟨v,hv,hb,hs,hl,ho,hz⟩
  · exact Or.inl ⟨j, p, eq, guardedPart_label listed, hz⟩
  · exact Or.inr ⟨v, mem_guardedPart.mpr ⟨hv, hb, ho⟩, hb, hs, hl, ho, hz⟩

/-- A raw label used by the output is included among the guarded labels.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109. -/
theorem derivativeTail_requested (hm : 0 < m) {R : PacketRequest m n k b}
    (O : PacketRequest m n k b) {sign : Bool} {α : PacketLabel m}
    (h : R.RequestedMainLabel sign α) :
    (tailRequested ⟨0, hm⟩ 0 (derivativeWindow R O)).RequestedMainLabel sign α := by
  classical
  rcases h with hl | ⟨v,hv,hb,hs,hl,ho⟩
  · exact Or.inl ((tailRequested_refines ⟨0, hm⟩ 0 (derivativeWindow R O)).1 (guardedPart_label hl))
  · exact Or.inr ⟨v, mem_guardedPart.mpr ⟨hv, hb, ho⟩, hb, hs, hl, ho⟩

/-- Adding the two root labels preserves the requested occurrence.
Source: 04-calculus.tex:95–109,356–402. -/
theorem derivativeTail_used (hm : 0 < m) {R : PacketRequest m n k b}
    (O : PacketRequest m n k b) {T : PacketTest F n b O}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : T.MainDemandAt R sign α z) :
    T.MainDemandAt (tailRequested ⟨0, hm⟩ 0 (derivativeWindow R O)) sign α z := by
  rcases derivativeWindow_used O h with ⟨j,p,eq,hl,hz⟩ | hu
  · exact Or.inl ⟨j,p,eq,(tailRequested_refines ⟨0, hm⟩ 0 (derivativeWindow R O)).1 hl,hz⟩
  · exact Or.inr hu

/-- The guarded request retains every actual use, and the background
representatives stay fixed. Thus the derivative evaluation covers the same
point even when a later family has a different starting anchor.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,356–402. -/
theorem derivativeEvaluation_covers {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev)
    (stable : TailBackstepStable T') :
    PreparedCoverageTransport (rootPrepare hm T') (rootPrepare_refines hm T') ev := by
  intro R O hPO T E z cover
  have ref := PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO)
  constructor
  · intro sign α used
    rw [hdom R O hPO T E]
    have active : T.MainDemandAt R sign α z :=
      PacketTest.mainDemandAt_mono (T.ownerRegion_weaken_subset ref) used
    exact stable.covers (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E z cover sign α (derivativeTail_used hm O active)
  · intro v hv l hb ho hz
    rw [(hspec.2.2.1 R O hPO T E l v.sign v.label).1]
    exact (cover.weaken ref).2 v hv l hb ho hz

/-- Listed terminal coefficients and actual occurrences are both kept in
the derivative tail. Source: 04-calculus.tex:95–109,407–415. -/
theorem derivativeTail_loss (hm : 0 < m) {R : PacketRequest m n k b}
    (O : PacketRequest m n k b) {T : PacketTest F n b O}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : T.MainLossDemandAt R sign α z) :
    T.MainLossDemandAt (tailRequested ⟨0, hm⟩ 0 (derivativeWindow R O)) sign α z :=
  h.imp (derivativeTail_used hm O) fun ht =>
    ⟨ht.1, (tailRequested_refines ⟨0, hm⟩ 0 (derivativeWindow R O)).1 (guardedPart_label ht.2)⟩

/-- The selected background occurrence of a sublist keeps its owner.
Source: 04-calculus.tex:95–109,141–158. -/
theorem derivativeBackground_used {R O : PacketRequest m n k b}
    (h : R.Refines O) {T : PacketTest F n b O}
    {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (u : T.BackgroundDemandAt R l sign α z) : T.BackgroundDemandAt O l sign α z := by
  obtain ⟨v, hv, rest⟩ := u
  exact ⟨v, h.2.2.2.1 v hv, rest⟩

/-- No extra demand on the packet is made when the time interval is
extended to the prepared family's own interval.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,288–313. -/
theorem derivativeWindow_demand {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (stable : TailBackstepStable T')
    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O) :
    (T'.demand (derivativeWindow R O) (rootTailRequest hm _)).Refines O :=
  tail_demand_withBackstep stable (rootTailRequest hm (guardedPart R))
    ((rootPrepare_demand hm T' R).trans hPO)
    ((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.2.2.2.2.1

/-- Tail evaluations along weakened tests have the same raw lifts, since those are fixed by the
lifts of the evaluation (`TailEvalOn.lift`, `TailEvalOn.terminal_lift`). -/
private theorem tailEval_raw_lift_eq {Tag : Type} {S S' : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {E₁ : PacketEvaluation C T₁} {E₂ : PacketEvaluation C T₂}
    (L₁ : TailEvalOn S V E₁) (L₂ : TailEvalOn S' V E₂)
    (hlift : E₁.lift = E₂.lift) (hterm : E₁.terminalLift = E₂.terminalLift)
    (sign : Bool) (ℓ : PacketLabel m) :
    (L₁.raw sign ℓ).lift = (L₂.raw sign ℓ).lift := by
  have key : ∀ (j : Fin (m + 1)) (α : Space j.val),
      (L₁.raw sign ⟨j, α⟩).lift = (L₂.raw sign ⟨j, α⟩).lift := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro α
      exact (L₁.terminal_lift sign α).trans ((congrFun hterm sign).trans
        (L₂.terminal_lift sign α).symm)
    · intro α
      exact (L₁.lift sign j' α).trans ((congrFun (congrFun hlift sign) j').trans
        (L₂.lift sign j' α).symm)
  exact key ℓ.1 ℓ.2

/-- The output evaluation has, at every label, the domain of the derivative tail's evaluation
at the base test. Source: 04-calculus.tex:46–77,95–109,356–402. -/
theorem derivOutput_domain_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hdom : DerivEvaluateDomains hm T' core ev) (stable : TailBackstepStable T')
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (i : ι) (sign : Bool)
    (ℓ : PacketLabel m) :
    (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).domain sign ℓ =
      (T'.evaluate (derivativeWindow R O) (rootTailRequest hm _) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)).domain sign ℓ := by
  have h1 := hdom R O hPO (A_base.test i) (E_base i) sign ℓ
  have hc : R.backstep ≤ O.backstep :=
    ((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.2.2.2.2.1
  have hext := stable.domain (guardedPart R) (rootTailRequest hm _) O.backstep hc
    (rootTailRequest hm _) O ((rootPrepare_demand hm T' R).trans hPO)
      (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)
  exact h1.trans (congrFun (congrFun hext.symm sign) ℓ)

/-- At a point of the output domain of any label, the output raw jet is the derivative tail's raw
jet at the base test. Source: 04-calculus.tex:46–77,95–109,356–402. -/
theorem derivOutputRaw_jet_label {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev) (stable : TailBackstepStable T')
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (i : ι) (sign : Bool)
    (ℓ : PacketLabel m) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).domain sign ℓ) :
    ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).raw sign ℓ).jet w z =
      ((T'.evaluate (derivativeWindow R O) (rootTailRequest hm _) O
          (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)).raw
        sign ℓ).jet w z := by
  let Lev_prep := T'.evaluate (guardedPart R) (rootTailRequest hm _) O
    ((rootPrepare_demand hm T' R).trans hPO) (A_base.test i) (E_base i)
  let Lev_base := T'.evaluate (derivativeWindow R O) (rootTailRequest hm _) O
    (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)
  have hdom_prep : z ∈ Lev_prep.domain sign ℓ := by
    rw [← hdom R O hPO (A_base.test i) (E_base i) sign ℓ]
    exact hz
  have hdom_base : z ∈ Lev_base.domain sign ℓ := by
    rw [← derivOutput_domain_eq hm T' core ev hdom stable hPO A_base E_base i sign ℓ]
    exact hz
  have hspec_raw := (hspec.2.1 R O hPO (A_base.test i) (E_base i) sign ℓ).2 w z hz hdom_prep
  have hlift : ∀ ℓ', (Lev_prep.raw sign ℓ').lift = (Lev_base.raw sign ℓ').lift :=
    fun ℓ' => tailEval_raw_lift_eq Lev_prep Lev_base rfl rfl sign ℓ'
  exact hspec_raw.trans (liftedEvaluation_jet_agree (Lev_prep.raw sign ℓ)
    (Lev_base.raw sign ℓ) (hlift ℓ) rfl z hdom_prep hdom_base w)

end Hilbert16.IndependentDerivatives
