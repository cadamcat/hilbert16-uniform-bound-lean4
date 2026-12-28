import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBackgrounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCoefBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRawSourceTools
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceFamilies
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # The source decomposition of an output raw on one test

On a test of the weakened family, the defect of a requested output raw at a requested word is the
finite sum of the coefficients of its defect identity times the members' sources of their prefixes
at the sub-words, each cut to the output's paid region. At a numerical loss level small against the
members' source precisions, each coefficient is absorbed by the part `1 - λ` of the precision of
its source: the output's sources have the members' mechanisms, costs and lower costs, the part `λ`
of their precisions and their prefactors times one fixed factor, and are nonzero only at active
points of the members' sources.
Source: `03-separation.tex:174–205`, `04-calculus.tex:101–127,245–285,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## The members' decompositions at the sub-words -/

theorem subword_mem {R O : PacketRequest m n k b}
    (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    (t : Fin (wordSplits word).length) : ((wordSplits word)[t.1]'t.2).2 ∈ O.derivatives := by
  have hmem : (wordSplits word)[t.1]'t.2 ∈ wordSplits word := by simp
  have h' := wordSplits_length word _ hmem
  have hwl : word.length ≤ R.derivatives.sup List.length := Finset.le_sup (f := List.length) hw
  exact hwords _ (by omega)

section Decompositions

variable {R O : PacketRequest m n k b} (hsrc : (sourceRequest A R).Refines O)
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  {ι : Type} {fam : ControlledPacketTests F b O ι} {E : ∀ i, PacketEvaluation C (fam.test i)}
  {Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)} (J : AnalyticJointEstimates fam E Em)
  {sign : Bool} {j : Fin m} {α : Space j.val} (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)

/-- A member's decomposition of its zero prefix at a sub-word. -/
def zeroDecomp (i : ι) (e : Fin s) {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ R.derivatives) (dir : DefectDirection (n + k)) (t : Fin (wordSplits word).length) :
    SourceDecomposition (Em i e) sign j (.raw sign ⟨j.castSucc, 0⟩) ((wordSplits word)[t.1]'t.2).2 dir
      (J.member e).threshold :=
  (J.member e).sources i sign j _
    (requestedSourceObject_member hsrc hα (zero_mem_sourcePrefixes A sign j.castSucc α)) _
    (subword_mem hwords hw t) dir

/-- A member's decomposition of a letter at a sub-word. -/
def letterDecomp (i : ι) (p : CompletedPrefixTaylorIndex A sign j.castSucc α)
    (q : Fin p.1.val.length) {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ R.derivatives) (dir : DefectDirection (n + k)) (t : Fin (wordSplits word).length) :
    SourceDecomposition (Em i (p.2.val q)) sign j
      (.raw sign ⟨j.castSucc, exponentCoordinates j.castSucc.val (p.1.val.get q)⟩)
      ((wordSplits word)[t.1]'t.2).2 dir (J.member (p.2.val q)).threshold :=
  (J.member (p.2.val q)).sources i sign j _
    (requestedSourceObject_member hsrc hα (letter_mem_sourcePrefixes A sign j.castSucc α p q)) _
    (subword_mem hwords hw t) dir

/-- The member's source index of a source of its zero-prefix decomposition. -/
def zeroIndex (i : ι) (e : Fin s) {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ R.derivatives) (dir : DefectDirection (n + k)) (t : Fin (wordSplits word).length)
    (r : Fin (zeroDecomp hsrc hwords J hα i e hw dir t).count) :
    PacketSourceIndex (J.member e).toUniformPacketBounds :=
  ⟨i, sign, j, _, requestedSourceObject_member hsrc hα (zero_mem_sourcePrefixes A sign j.castSucc α),
    _, subword_mem hwords hw t, dir, r⟩

/-- The member's source index of a source of a letter decomposition. -/
def letterIndex (i : ι) (p : CompletedPrefixTaylorIndex A sign j.castSucc α)
    (q : Fin p.1.val.length) {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ R.derivatives) (dir : DefectDirection (n + k)) (t : Fin (wordSplits word).length)
    (r : Fin (letterDecomp hsrc hwords J hα i p q hw dir t).count) :
    PacketSourceIndex (J.member (p.2.val q)).toUniformPacketBounds :=
  ⟨i, sign, j, _,
    requestedSourceObject_member hsrc hα (letter_mem_sourcePrefixes A sign j.castSucc α p q),
    _, subword_mem hwords hw t, dir, r⟩

end Decompositions

/-! ## Values of member sources -/

section MemberValue

variable {H : RegularOperation A B} {rm : Room A H.domain} {Rq : PacketRequest m n k b}
  {T : PacketTest F n b Rq} {E : PacketEvaluation C T}
  {members : ∀ i, PacketEvaluation (A.core i) T} {window : RateThreshold m}
  {ready : ∀ᶠ u in atTop, window.Ready T.path u}
  {covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt Rq sign α z →
    z ∈ outputDomain H T E members sign α}

theorem memberSource_value_ne {sign : Bool} {j : Fin m} {Hth : RateThreshold m} {e : Fin s}
    {src : PacketSource (members e) sign j Hth} {z : ℂ}
    (hz : (memberSource H rm T E members window ready covers e src).value z ≠ 0) :
    src.value z ≠ 0 := hz

end MemberValue

/-! ## Output sources from member sources -/

section Output

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- The paid region of an output raw on a test of the weakened family. -/
abbrev paidRegion (i : ι) (Hth : RateThreshold m) (sign : Bool) (j : Fin m) (α : Space j.val) :
    Set ℂ :=
  ((fam.weaken h htay).test i).sourceRegion Hth sign j
    (PacketAtom.raw sign ⟨j.castSucc, α⟩ : PacketAtom (core H rm))

/-- An output source comes from a member's source: it has the member's mechanism, cost and lower
cost, the fraction `lam` of its precision and its prefactor times `e^c`, and it is nonzero only at
active points of the member's source. -/
def MemberSourceOf (i : ι) (sign : Bool) (j : Fin m) {Hth : RateThreshold m}
    (src : PacketSource (Out i) sign j Hth) (lam c : ℝ) : Prop :=
  ∃ (e : Fin s) (atom : PacketAtom (A.core e)) (hreq : RequestedSourceObject O sign j atom)
    (word' : List (ComplexDerivativeSlot (n + k))) (hw' : word' ∈ O.derivatives)
    (dir' : DefectDirection (n + k))
    (r : Fin ((J.member e).sources i sign j atom hreq word' hw' dir').count),
    src.mechanism = memberMechanism H rm e
        (((J.member e).sources i sign j atom hreq word' hw' dir').source r).mechanism ∧
      src.cost = (((J.member e).sources i sign j atom hreq word' hw' dir').source r).cost ∧
      src.costLower =
        (((J.member e).sources i sign j atom hreq word' hw' dir').source r).costLower ∧
      src.precision =
        lam * (((J.member e).sources i sign j atom hreq word' hw' dir').source r).precision ∧
      src.prefactor =
        (((J.member e).sources i sign j atom hreq word' hw' dir').source r).prefactor *
          Real.exp c ∧
      ∀ z, src.value z ≠ 0 → z ∈ (⟨i, sign, j, atom, hreq, word', hw', dir', r⟩ :
        PacketSourceIndex (J.member e).toUniformPacketBounds).active

theorem memberSourceOf_strengthen (i : ι) (sign : Bool) (j : Fin m) {H₀ H₁ : RateThreshold m}
    (hReady : ∀ u, H₁.Ready ((fam.weaken h htay).test i).path u →
      H₀.Ready ((fam.weaken h htay).test i).path u)
    {src : PacketSource (Out i) sign j H₀} {lam c : ℝ}
    (hs : MemberSourceOf H rm h htay fam E Em window ready covers J i sign j src lam c) :
    MemberSourceOf H rm h htay fam E Em window ready covers J i sign j
      (sourceStrengthen hReady src) lam c := by
  obtain ⟨e, atom, hreq, w', hw', d', r, h1, h2, h3, h4, h5, h6⟩ := hs
  exact ⟨e, atom, hreq, w', hw', d', r, h1, h2, h3, h4, h5, h6⟩

variable {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  {Hs : RateThreshold m}
  (hsW : ∀ i u, Hs.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
  (hsM : ∀ e i u, Hs.Ready (fam.test i).path u → (J.member e).threshold.Ready (fam.test i).path u)
  (hswin : ∀ i u, Hs.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
  {ε K' : ℝ} (hε : 0 ≤ ε) (hK' : 0 ≤ K')
  (hcross : ∀ e e' (src : PacketSourceIndex (J.member e).toUniformPacketBounds),
    NumericalCrossLossAt (J.member e').toUniformPacketBounds
      (J.member e').fixedSourceLossData src Hs ε K' J.joinWeight)
  {pm : ℝ} (hpm0 : 0 < pm) (hpmM : ∀ e, pm ≤ (J.member e).sourcePrecision)

include hB hsrc W hwords hlift hsW hsM hswin hε hK' hcross hpm0 hpmM in
/-- **The source decomposition of an output raw on one test.** -/
theorem output_raw_decomposition (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) {Kc : ℝ} (hKc0 : 0 ≤ Kc)
    (hKc : ∀ {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
      (members : ∀ i, PacketEvaluation (A.core i) T) (z : ℂ),
      (fun i => ((members i).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius →
      (∀ i (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length →
        w.length ≤ R.derivatives.sup List.length →
        ‖((members i).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ W.jetBound) →
      CoeffJetBound H members sign j.castSucc α z (R.derivatives.sup List.length) Kc)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (habs : (maxWordLength A sign j.castSucc α : ℝ) * (ε / min 1 pm) ≤ (1 - lam) * pm)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (dir : DefectDirection (n + k)) :
    ∃ D : SourceDecomposition (Out i) sign j (.raw sign ⟨j.castSucc, α⟩) word dir Hs,
      D.count ≤ (Fintype.card (CompletedPrefixTaylorIndex A sign j.castSucc α × Fin s ×
          Fin (wordSplits word).length) +
        Fintype.card (Σ p : CompletedPrefixTaylorIndex A sign j.castSucc α,
          Fin p.1.val.length × Fin (wordSplits word).length)) * ∑ e, (J.member e).sourceCount ∧
      ∀ q, MemberSourceOf H rm h htay fam E Em window ready covers J i sign j (D.source q) lam
        (Real.log (max 1 ((2 : ℝ) ^ (R.derivatives.sup List.length) * Kc *
          ((2 : ℝ) ^ (R.derivatives.sup List.length)) ^ maxWordLength A sign j.castSucc α)) +
          maxWordLength A sign j.castSucc α * K') := by
  classical
  have hwl : word.length ≤ R.derivatives.sup List.length := Finset.le_sup (f := List.length) hw
  have hp1 : 0 < min 1 pm := lt_min one_pos hpm0
  have hzO : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α,
      z ∈ (Out i).domain sign ⟨j.castSucc, α⟩ := fun z hz =>
    covers i sign ⟨j.castSucc, α⟩ z ⟨hz.1.2.1, hswin i _ hz.1.2.2⟩ hz.2
  have hroomO : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α,
      z ∈ ((fam.test i).geometry.room sign j).domain := fun z hz =>
    (fam.test i).weaken_domain_subset h
      (((fam.weaken h htay).test i).admittedRegion_subset_domain Hs sign j .band hz.1)
  have hwinW : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α, (fam.test i).InWindow Hw z.re :=
    fun z hz => inWindow_weaken (T := fam.test i) h (hsW i) hz.1.2
  have hread : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α,
      ZeroPrefixReadAt (fam.test i) (Em i) sign j.castSucc z := fun z hz =>
    ⟨fun e => (hzO z hz).2 e 0 (zero_mem_sourcePrefixes A sign j.castSucc α),
      Or.inl ⟨j.isLt, (fam.test i).ownerRegion_weaken_subset h sign j .band hz.1.1⟩⟩
  have hball : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α,
      (fun e => ((Em i e).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius := fun z hz =>
    Metric.closedBall_subset_closedBall (half_le_self W.radius_positive.le)
      (W.admit i sign j.castSucc z (hwinW z hz) (hread z hz))
  have hL : ∀ (e : Fin s) (ν : Space j.castSucc.val),
      (((Em i e).weaken h).raw sign ⟨j.castSucc, ν⟩).lift =
        ((Out i).raw sign ⟨j.castSucc, α⟩).lift := by
    intro e ν
    rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift]
    exact hlift i e sign j
  have hpt : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α,
      DefectPoint H rm (Out i) (fun e => (Em i e).weaken h) sign j.castSucc α z := fun z hz =>
    ⟨hzO z hz, fun e => (hzO z hz).2 e 0 (zero_mem_sourcePrefixes A sign j.castSucc α),
      fun e ν hν => (hzO z hz).2 e _ (wordLetters_mem_sourcePrefixes hν), W.ball (hball z hz)⟩
  have hcoeff : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α,
      CoeffJetBound H (fun e => (Em i e).weaken h) sign j.castSucc α z
        (R.derivatives.sup List.length) Kc := fun z hz =>
    hKc (fun e => (Em i e).weaken h) z (hball z hz)
      (fun e w h1 h2 => W.base i sign j.castSucc z (hwinW z hz) (hread z hz) e w h1 h2)
  -- the members' sources restricted to the output's paid region
  have h₀ : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α, ∀ (e : Fin s)
      (t : Fin (wordSplits word).length),
      liftedDefect (((Em i e).weaken h).raw sign ⟨j.castSucc, 0⟩) ((wordSplits word)[t.1]'t.2).2
          dir z =
        ∑ r, (restrictSource (sourceWeaken h hB (Em i e) (hsM e i)
          ((zeroDecomp hsrc hwords J hα i e hw dir t).source r))
            (paidRegion H rm h htay fam i Hs sign j α)).value z := by
    intro z hz e t
    simp only [restrictSource_value_of_mem _ hz]
    exact raw_defect_weaken_sum h hB (Em i e) (hsM e i) (zeroDecomp hsrc hwords J hα i e hw dir t)
      (sourceRegion_member hsrc h (T := fam.test i) (hsM e i) (zero_mem_sourcePrefixes A sign j.castSucc α) hz)
  have h₁ : ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α,
      ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc α) (q : Fin p.1.val.length)
      (t : Fin (wordSplits word).length),
      liftedDefect (((Em i (p.2.val q)).weaken h).raw sign
          ⟨j.castSucc, exponentCoordinates j.castSucc.val (p.1.val.get q)⟩)
          ((wordSplits word)[t.1]'t.2).2 dir z =
        ∑ r, (restrictSource (sourceWeaken h hB (Em i (p.2.val q)) (hsM (p.2.val q) i)
          ((letterDecomp hsrc hwords J hα i p q hw dir t).source r))
            (paidRegion H rm h htay fam i Hs sign j α)).value z := by
    intro z hz p q t
    simp only [restrictSource_value_of_mem _ hz]
    exact raw_defect_weaken_sum h hB (Em i (p.2.val q)) (hsM (p.2.val q) i)
      (letterDecomp hsrc hwords J hα i p q hw dir t)
      (sourceRegion_member hsrc h (T := fam.test i) (hsM (p.2.val q) i)
        (letter_mem_sourcePrefixes A sign j.castSucc α p q) hz)
  -- the letters lose at most the level over the lower cost bound, at every active point
  have hletters : ∀ (e : Fin s) (src : PacketSourceIndex (J.member e).toUniformPacketBounds),
      src.member = i → src.sign = sign → src.band = j →
      ∀ z ∈ paidRegion H rm h htay fam i Hs sign j α, z ∈ src.active →
      ∀ (e' : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e',
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ R.derivatives.sup List.length →
        logPlusNorm ((((Em i e').weaken h).raw sign
            ⟨j.castSucc, exponentCoordinates j.castSucc.val ν⟩).jet v z) ≤
          ε / min 1 pm * src.term.cost z + K' := by
    intro e src hi hs hj z hz hact e' ν hν v hv
    subst hi hs hj
    exact member_letter_loss J hε hcross hpm0 src
      ((hpmM e).trans ((J.member e).source_cost_lower src.member src.sign src.band src.atom
        src.requested src.word src.word_requested src.direction src.index))
      hact hz.1.2.2 e' (exponentCoordinates src.band.castSucc.val ν)
      (sourceRequest_mainDemandAt hsrc h (T := fam.test src.member) hz.2
        (wordLetters_mem_sourcePrefixes hν))
      ((hzO z hz).2 e' _ (wordLetters_mem_sourcePrefixes hν)) v (hwords v hv)
  have hcoef₀ : ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc α) (e : Fin s)
      (t : Fin (wordSplits word).length) (r : Fin (zeroDecomp hsrc hwords J hα i e hw dir t).count),
      ∀ z ∈ (((fam.weaken h htay).test i).geometry.room sign j).domain,
      Hs.Ready ((fam.weaken h htay).test i).path z.re →
      (restrictSource (sourceWeaken h hB (Em i e) (hsM e i)
          ((zeroDecomp hsrc hwords J hα i e hw dir t).source r))
            (paidRegion H rm h htay fam i Hs sign j α)).value z ≠ 0 →
      logPlusNorm (outputCoefZero H rm (Out i) (fun e => (Em i e).weaken h) sign j.castSucc α
          hL word p e t z) ≤
        (1 - lam) * ((zeroDecomp hsrc hwords J hα i e hw dir t).source r).precision *
            ((zeroDecomp hsrc hwords J hα i e hw dir t).source r).cost z +
          (Real.log (max 1 ((2 : ℝ) ^ (R.derivatives.sup List.length) * Kc *
            ((2 : ℝ) ^ (R.derivatives.sup List.length)) ^ maxWordLength A sign j.castSucc α)) +
            maxWordLength A sign j.castSucc α * K') := by
    intro p e t r z _ hr hv
    obtain ⟨hzP, hv'⟩ := restrictSource_value_ne hv
    have hact : z ∈ (zeroIndex hsrc hwords J hα i e hw dir t r).active :=
      ⟨sourceRegion_member hsrc h (T := fam.test i) (hsM e i) (zero_mem_sourcePrefixes A sign j.castSucc α) hzP, hv'⟩
    have hcost : 0 ≤ ((zeroDecomp hsrc hwords J hα i e hw dir t).source r).cost z :=
      (((zeroDecomp hsrc hwords J hα i e hw dir t).source r).cost_positive z (hroomO z hzP)
        (hsM e i _ hr) hv').le
    have habs' := outputCoefZero_absorb H rm (Out i) (fun e => (Em i e).weaken h) sign j.castSucc α
      hL word (z := z) (K := Kc) (ε := ε / min 1 pm)
      (U := ((zeroDecomp hsrc hwords J hα i e hw dir t).source r).cost z) (P := pm)
      (lam := lam) hKc0 (div_nonneg hε hp1.le) hK' hcost hwl habs (fun _ => hcoeff z hzP)
      (fun _ => hletters e (zeroIndex hsrc hwords J hα i e hw dir t r) rfl rfl rfl z hzP hact) p e t
    have hprec : pm ≤ ((zeroDecomp hsrc hwords J hα i e hw dir t).source r).precision :=
      (hpmM e).trans ((J.member e).source_precision i sign j _ _ _ _ dir r)
    have hmul : (1 - lam) * pm * ((zeroDecomp hsrc hwords J hα i e hw dir t).source r).cost z ≤
        (1 - lam) * ((zeroDecomp hsrc hwords J hα i e hw dir t).source r).precision *
          ((zeroDecomp hsrc hwords J hα i e hw dir t).source r).cost z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprec (sub_nonneg.mpr hlam1)) hcost
    linarith
  have hcoef₁ : ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc α) (q : Fin p.1.val.length)
      (t : Fin (wordSplits word).length)
      (r : Fin (letterDecomp hsrc hwords J hα i p q hw dir t).count),
      ∀ z ∈ (((fam.weaken h htay).test i).geometry.room sign j).domain,
      Hs.Ready ((fam.weaken h htay).test i).path z.re →
      (restrictSource (sourceWeaken h hB (Em i (p.2.val q)) (hsM (p.2.val q) i)
          ((letterDecomp hsrc hwords J hα i p q hw dir t).source r))
            (paidRegion H rm h htay fam i Hs sign j α)).value z ≠ 0 →
      logPlusNorm (outputCoefFactor H rm (Out i) (fun e => (Em i e).weaken h) sign j.castSucc α
          hL word p q t z) ≤
        (1 - lam) * ((letterDecomp hsrc hwords J hα i p q hw dir t).source r).precision *
            ((letterDecomp hsrc hwords J hα i p q hw dir t).source r).cost z +
          (Real.log (max 1 ((2 : ℝ) ^ (R.derivatives.sup List.length) * Kc *
            ((2 : ℝ) ^ (R.derivatives.sup List.length)) ^ maxWordLength A sign j.castSucc α)) +
            maxWordLength A sign j.castSucc α * K') := by
    intro p q t r z _ hr hv
    obtain ⟨hzP, hv'⟩ := restrictSource_value_ne hv
    have hact : z ∈ (letterIndex hsrc hwords J hα i p q hw dir t r).active :=
      ⟨sourceRegion_member hsrc h (T := fam.test i) (hsM (p.2.val q) i)
        (letter_mem_sourcePrefixes A sign j.castSucc α p q) hzP, hv'⟩
    have hcost : 0 ≤ ((letterDecomp hsrc hwords J hα i p q hw dir t).source r).cost z :=
      (((letterDecomp hsrc hwords J hα i p q hw dir t).source r).cost_positive z (hroomO z hzP)
        (hsM (p.2.val q) i _ hr) hv').le
    have habs' := outputCoefFactor_absorb H rm (Out i) (fun e => (Em i e).weaken h) sign
      j.castSucc α hL word (z := z) (K := Kc) (ε := ε / min 1 pm)
      (U := ((letterDecomp hsrc hwords J hα i p q hw dir t).source r).cost z) (P := pm)
      (lam := lam) hKc0 (div_nonneg hε hp1.le) hK' hcost hwl habs (fun _ => hcoeff z hzP)
      (fun _ => hletters (p.2.val q) (letterIndex hsrc hwords J hα i p q hw dir t r) rfl rfl rfl
        z hzP hact) p q t
    have hprec : pm ≤ ((letterDecomp hsrc hwords J hα i p q hw dir t).source r).precision :=
      (hpmM (p.2.val q)).trans ((J.member (p.2.val q)).source_precision i sign j _ _ _ _ dir r)
    have hmul : (1 - lam) * pm *
          ((letterDecomp hsrc hwords J hα i p q hw dir t).source r).cost z ≤
        (1 - lam) * ((letterDecomp hsrc hwords J hα i p q hw dir t).source r).precision *
          ((letterDecomp hsrc hwords J hα i p q hw dir t).source r).cost z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprec (sub_nonneg.mpr hlam1)) hcost
    linarith
  obtain ⟨D, hcount, hprops⟩ := raw_sourceDecomposition_families H rm ((fam.weaken h htay).test i)
    ((E i).weaken h) (fun e => (Em i e).weaken h) (window i) (ready i) (covers i) sign j α word dir
    Hs hL hpt
    (fun e t => (zeroDecomp hsrc hwords J hα i e hw dir t).count)
    (fun e t r => restrictSource (sourceWeaken h hB (Em i e) (hsM e i)
      ((zeroDecomp hsrc hwords J hα i e hw dir t).source r))
        (paidRegion H rm h htay fam i Hs sign j α)) h₀
    (fun p q t => (letterDecomp hsrc hwords J hα i p q hw dir t).count)
    (fun p q t r => restrictSource (sourceWeaken h hB (Em i (p.2.val q)) (hsM (p.2.val q) i)
      ((letterDecomp hsrc hwords J hα i p q hw dir t).source r))
        (paidRegion H rm h htay fam i Hs sign j α)) h₁
    (fun hj0 => ⟨fun e t => (zeroDecomp hsrc hwords J hα i e hw dir t).root_count hj0,
      fun p q t => (letterDecomp hsrc hwords J hα i p q hw dir t).root_count hj0⟩)
    lam _ hlam0 hcoef₀ hcoef₁
  refine ⟨D, ?_, ?_⟩
  · rw [hcount]
    have hb0 : ∀ x : CompletedPrefixTaylorIndex A sign j.castSucc α × Fin s ×
        Fin (wordSplits word).length,
        (zeroDecomp hsrc hwords J hα i x.2.1 hw dir x.2.2).count ≤ ∑ e, (J.member e).sourceCount :=
      fun x => ((J.member x.2.1).source_count i sign j _ _ _ _ dir).trans
        (Finset.single_le_sum (f := fun e => (J.member e).sourceCount) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _))
    have hb1 : ∀ x : (Σ p : CompletedPrefixTaylorIndex A sign j.castSucc α,
        Fin p.1.val.length × Fin (wordSplits word).length),
        (letterDecomp hsrc hwords J hα i x.1 x.2.1 hw dir x.2.2).count ≤
          ∑ e, (J.member e).sourceCount :=
      fun x => ((J.member (x.1.2.val x.2.1)).source_count i sign j _ _ _ _ dir).trans
        (Finset.single_le_sum (f := fun e => (J.member e).sourceCount) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _))
    calc _ ≤ (∑ _x : CompletedPrefixTaylorIndex A sign j.castSucc α × Fin s ×
            Fin (wordSplits word).length, ∑ e, (J.member e).sourceCount) +
          ∑ _x : (Σ p : CompletedPrefixTaylorIndex A sign j.castSucc α,
            Fin p.1.val.length × Fin (wordSplits word).length), ∑ e, (J.member e).sourceCount :=
          add_le_add (Finset.sum_le_sum fun x _ => hb0 x) (Finset.sum_le_sum fun x _ => hb1 x)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, add_mul]
  · intro q
    obtain ⟨e, src, f, hmem, hf, hDq⟩ := hprops q
    rcases hmem with ⟨t, r, hheq⟩ | ⟨p, q', t, r, hpe, hheq⟩
    · obtain rfl := eq_of_heq hheq
      refine ⟨e, _, requestedSourceObject_member hsrc hα (zero_mem_sourcePrefixes A sign j.castSucc α),
        _, subword_mem hwords hw t, dir, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hDq]; rfl
      · rw [hDq]; rfl
      · rw [hDq]; rfl
      · rw [hDq]; rfl
      · rw [hDq]; rfl
      · intro z hz
        rw [hDq] at hz
        obtain ⟨hzP, hv'⟩ := restrictSource_value_ne
          (memberSource_value_ne (factorSource_value_ne _ _ _ _ _ _ hz))
        exact ⟨sourceRegion_member hsrc h (T := fam.test i) (hsM e i) (zero_mem_sourcePrefixes A sign j.castSucc α)
          hzP, hv'⟩
    · subst hpe
      obtain rfl := eq_of_heq hheq
      refine ⟨p.2.val q', _,
        requestedSourceObject_member hsrc hα (letter_mem_sourcePrefixes A sign j.castSucc α p q'),
        _, subword_mem hwords hw t, dir, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hDq]; rfl
      · rw [hDq]; rfl
      · rw [hDq]; rfl
      · rw [hDq]; rfl
      · rw [hDq]; rfl
      · intro z hz
        rw [hDq] at hz
        obtain ⟨hzP, hv'⟩ := restrictSource_value_ne
          (memberSource_value_ne (factorSource_value_ne _ _ _ _ _ _ hz))
        exact ⟨sourceRegion_member hsrc h (T := fam.test i) (hsM (p.2.val q') i)
          (letter_mem_sourcePrefixes A sign j.castSucc α p q') hzP, hv'⟩

end Output

#print axioms output_raw_decomposition

end Hilbert16.CleanRoom.PositiveAnalytic
