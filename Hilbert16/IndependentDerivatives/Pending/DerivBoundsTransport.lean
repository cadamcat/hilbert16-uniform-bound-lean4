import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.DerivFixedSourceData
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivSourceLossEvent
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.Retest.JetProduct
/-!
# Bounds transport of the derivative core

Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,245–313,356–402,403–489.
-/

noncomputable section

universe u

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

open Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- The derivative source decompositions and normalization data are fixed first.
Their numerical source event uses the tail's fixed raw and join coefficient pair.
The packet's background transitions retain their actual formula evaluations,
jet identities and source truncations. Prepared transport combines the raw
callback with the background, normalization and current-scale inequalities. -/
/-- Background labels of a larger request are requested by the smaller one, when
every use of the smaller request is a use of the larger. -/
private theorem requestedBackgroundLabel_of_larger {S W : PacketRequest m n k b}
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : RequestedBackgroundLabel W sign j α l) :
    RequestedBackgroundLabel S sign j α l := by
  obtain ⟨u, hu, hs, hb, hl⟩ := h
  exact ⟨u, huses u hu, hs, hb, hl⟩

/-- The output background-raw jets are the packet evaluation's background-raw jets. -/
private theorem derivOutputBackgroundRaw_jet_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι) (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).backgroundRaw l sign α).jet w z =
      ((E_base i).backgroundRaw l sign α).jet w z :=
  (hspec.2.2.1 R O hPO (A_base.test i) (E_base i) l sign α).2 w z

/-- The output background jets are the packet evaluation's background jets. -/
private theorem derivOutputBackground_jet_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι) (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (sign : Bool) (j l : Fin m) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).background sign j l).jet w z =
      ((E_base i).background sign j l).jet w z :=
  (hspec.2.2.2.1 R O hPO (A_base.test i) (E_base i) sign j l w z).1

/-- The output logarithm jets are the packet evaluation's logarithm jets. -/
private theorem derivOutputLogarithm_jet_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι) (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (sign : Bool) (j l : Fin m) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).logarithm sign j l).jet w z =
      ((E_base i).logarithm sign j l).jet w z :=
  (hspec.2.2.2.1 R O hPO (A_base.test i) (E_base i) sign j l w z).2


/-! ## Transporting sources, atoms and loss control to the derivative core -/

/-- Casting a type element down and back up returns it. -/
private theorem cast_symm_cast {α β : Sort u} (h : α = β) (a : α) :
    cast h.symm (cast h a) = a := by
  cases h
  rfl

/-- Casting a type element up and back down returns it. -/
private theorem cast_cast_symm {α β : Sort u} (h : α = β) (c : β) :
    cast h (cast h.symm c) = c := by
  cases h
  rfl

/-- A source mechanism of the packet is a source mechanism of the derivative core:
only the cutoff rule, which both cores share, changes type. -/
private def sourceMechanismCast {C : PacketCore Tag F n b} (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff) {j : Fin m} (mec : SourceMechanism C j) :
    SourceMechanism core j :=
  match mec with
  | .cutoff rule node earlier dependent child_later cosineNode later =>
      .cutoff (cast hcut.symm rule) node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier

/-- The mechanism cast keeps the join index. -/
private theorem sourceMechanismCast_joinIndex {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff) {j : Fin m}
    (mec : SourceMechanism C j) :
    (sourceMechanismCast core hcut mec).joinIndex = mec.joinIndex := by
  cases mec <;> rfl

/-- The mechanism cast keeps the permitted baseline. -/
private theorem sourceMechanismCast_baseline {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff) {j : Fin m}
    (mec : SourceMechanism C j) {R O : PacketRequest m n k b} {T : PacketTest F n b O}
    (hRO : R.Refines O) (sign : Bool) (z : ℂ) :
    (sourceMechanismCast core hcut mec).baseline sign (T.weaken hRO) z =
      mec.baseline sign T z := by
  cases mec with
  | cutoff rule node earlier dependent child_later cosineNode later =>
      cases cosineNode <;> rfl
  | join node earlier => rfl

/-- The mechanism cast keeps the region: the cutoff domains and cutoff jets of the
two evaluations agree. -/
private theorem sourceMechanismCast_region {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    {R O : PacketRequest m n k b} {T : PacketTest F n b O} (hRO : R.Refines O)
    (hback : R.backstep = O.backstep)
    {E : PacketEvaluation C T} {E' : PacketEvaluation core (T.weaken hRO)}
    (hCD : ∀ c, E'.cutoffDomain c = E.cutoffDomain (cast hcut c))
    (hCJ : ∀ c word z, (E'.cutoff c).jet word z = (E.cutoff (cast hcut c)).jet word z)
    {j : Fin m} (mec : SourceMechanism C j) (sign : Bool) :
    (sourceMechanismCast core hcut mec).region E' sign = mec.region E sign := by
  cases mec with
  | cutoff rule node earlier dependent child_later cosineNode later =>
      have hcast : cast hcut (cast hcut.symm rule) = rule := cast_cast_symm hcut rule
      have hCD' : E'.cutoffDomain (cast hcut.symm rule) = E.cutoffDomain rule := by
        rw [hCD, hcast]
      have hfun : (E.cutoff (cast hcut (cast hcut.symm rule))).jet = (E.cutoff rule).jet :=
        congrArg (fun c => (E.cutoff c).jet) hcast
      have hCJ' : ∀ word z,
          (E'.cutoff (cast hcut.symm rule)).jet word z = (E.cutoff rule).jet word z := by
        intro word z
        exact (hCJ (cast hcut.symm rule) word z).trans (congrFun (congrFun hfun word) z)
      ext z
      simp only [sourceMechanismCast, SourceMechanism.region, hCD', hCJ']
  | join node earlier =>
    exact congrArg BandRoom.collar (T.weaken_room_of_backstep hRO hback sign node)



/-- `liftedDefect` depends only on the jet family at the point. -/
private theorem liftedDefect_congr_on_jet {d : ℕ} {Tag : Type} {g₁ g₂ : LiftedFunction Tag d}
    {D₁ D₂ : Set ℂ} {I : ℂ → ComplexSpace d}
    {L₁ : LiftedEvaluation g₁ D₁ I} {L₂ : LiftedEvaluation g₂ D₂ I}
    (hD : IsOpen D₁)
    (hjet : ∀ (u : List (ComplexDerivativeSlot d)) {y : ℂ}, y ∈ D₁ → L₁.jet u y = L₂.jet u y)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) {z : ℂ}
    (hz : z ∈ D₁) :
    liftedDefect L₁ word direction z = liftedDefect L₂ word direction z := by
  cases direction with
  | independent jj => simp only [liftedDefect, hjet _ hz]
  | path =>
      simp only [liftedDefect]
      have hev : L₁.jet word =ᶠ[𝓝 z] L₂.jet word := by
        filter_upwards [hD.mem_nhds hz] with y hy
        exact hjet word hy
      rw [hev.fderiv_eq]


/-! ## Independence of the transition composite on the atom representatives -/

/-- Two functions have the same independent jets at a point. -/
private def JetEqAt {d : ℕ} (f g : ComplexSpace d → ℂ) (x : ComplexSpace d) : Prop :=
  ∀ w, complexIndependentJet w f x = complexIndependentJet w g x

/-- Jets of a constant multiple. -/
private theorem independentJet_constMul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ) :
    ∀ (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet w (fun y => c * f y) x = c * complexIndependentJet w f x := by
  intro w
  induction w with
  | nil => intro x _; rfl
  | cons s rest ih =>
      intro x hx
      have he : complexIndependentJet rest (fun y => c * f y) =ᶠ[𝓝 x]
          (fun y => c * complexIndependentJet rest f y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdiff : DifferentiableAt ℝ (complexIndependentJet rest f) x :=
        ((independentJet_smooth hU hf rest).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      simp only [complexIndependentJet]
      rw [he.fderiv_eq]
      simp only [fderiv_const_mul hdiff, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem jetEqAt_constMul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) {x : ComplexSpace d} (hx : x ∈ U) (c : ℂ)
    (h : JetEqAt f f' x) : JetEqAt (fun y => c * f y) (fun y => c * f' y) x := by
  intro w
  rw [independentJet_constMul hU hf c w hx, independentJet_constMul hU hf' c w hx, h w]

private theorem jetEqAt_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' g g' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hg' : ContDiffOn ℝ (⊤ : ℕ∞) g' U) {x : ComplexSpace d} (hx : x ∈ U)
    (hff' : JetEqAt f f' x) (hgg' : JetEqAt g g' x) :
    JetEqAt (fun y => f y + g y) (fun y => f' y + g' y) x := by
  intro w
  rw [independentJet_add hU hf hg w hx, independentJet_add hU hf' hg' w hx, hff' w, hgg' w]

private theorem jetEqAt_sub {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' g g' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hg' : ContDiffOn ℝ (⊤ : ℕ∞) g' U) {x : ComplexSpace d} (hx : x ∈ U)
    (hff' : JetEqAt f f' x) (hgg' : JetEqAt g g' x) :
    JetEqAt (fun y => f y - g y) (fun y => f' y - g' y) x := by
  have hneg : JetEqAt (fun y => (-1 : ℂ) * g y) (fun y => (-1 : ℂ) * g' y) x :=
    jetEqAt_constMul hU hg hg' hx (-1) hgg'
  have hgc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (-1 : ℂ) * g y) U :=
    ContDiffOn.mul contDiffOn_const hg
  have hgc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (-1 : ℂ) * g' y) U :=
    ContDiffOn.mul contDiffOn_const hg'
  have := jetEqAt_add hU hf hf' hgc hgc' hx hff' hneg
  simpa only [sub_eq_add_neg, neg_one_mul] using this

private theorem jetEqAt_mul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' g g' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hg' : ContDiffOn ℝ (⊤ : ℕ∞) g' U) {x : ComplexSpace d} (hx : x ∈ U)
    (hff' : JetEqAt f f' x) (hgg' : JetEqAt g g' x) :
    JetEqAt (fun y => f y * g y) (fun y => f' y * g' y) x := by
  intro w
  rw [independentJet_mul hU hf hg w hx, independentJet_mul hU hf' hg' w hx]
  apply list_sum_congr
  intro p _
  rw [hff' p.1, hgg' p.2]

private theorem jetEqAt_exp {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f f' : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) {x : ComplexSpace d} (hx : x ∈ U)
    (h : JetEqAt f f' x) :
    JetEqAt (fun y => Complex.exp (f y)) (fun y => Complex.exp (f' y)) x := by
  intro w
  have hdf : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f) y :=
    fun u y hy => ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have hdf' : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f') y :=
    fun u y hy => ((independentJet_smooth hU hf' u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  rw [expJetForm_correct w f U hU hdf x hx, expJetForm_correct w f' U hU hdf' x hx]
  have hmain : expJetEval (expJetForm w) f x = expJetEval (expJetForm w) f' x := by
    unfold expJetEval
    apply list_sum_congr
    intro p _
    obtain ⟨c, us⟩ := p
    have hmap : (us.map fun u => complexIndependentJet u f x)
        = (us.map fun u => complexIndependentJet u f' x) := by
      apply List.map_congr_left
      intro u _
      exact h u
    simp only [hmap]
  rw [hmain]
  exact congrArg (fun t => expJetEval (expJetForm w) f' x * Complex.exp t) (h [])

private theorem jetEqAt_finsetSum {d : ℕ} {ι : Type} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (s : Finset ι) {F G : ι → ComplexSpace d → ℂ} {x : ComplexSpace d} (hx : x ∈ U)
    (hFG : ∀ a ∈ s, JetEqAt (F a) (G a) x)
    (hF : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F a) U)
    (hG : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (G a) U) :
    JetEqAt (fun y => ∑ a ∈ s, F a y) (fun y => ∑ a ∈ s, G a y) x := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro w
      simp
  | insert a s ha ih =>
      have hFG' : ∀ b ∈ s, JetEqAt (F b) (G b) x := fun b hb => hFG b (Finset.mem_insert_of_mem hb)
      have hF' : ∀ b ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F b) U :=
        fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have hG' : ∀ b ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (G b) U :=
        fun b hb => hG b (Finset.mem_insert_of_mem hb)
      have ih' := ih hFG' hF' hG'
      have hFs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b ∈ s, F b y) U :=
        ContDiffOn.sum fun b hb => hF' b hb
      have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b ∈ s, G b y) U :=
        ContDiffOn.sum fun b hb => hG' b hb
      have := jetEqAt_add hU (hF a (Finset.mem_insert_self a s))
        (hG a (Finset.mem_insert_self a s)) hFs hGs hx
        (hFG a (Finset.mem_insert_self a s)) ih'
      simpa only [Finset.sum_insert ha] using this

/-- The scalar transition composite of one retained truncation. -/
private def transitionComposite {d : ℕ} (p : ComplexSpace d → ℂ)
    (cs : ℝ → ComplexSpace d → ℂ) (r : ComplexSpace d → ℂ) (terms : Finset ℝ) :
    ComplexSpace d → ℂ :=
  fun y => p y - ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r y)) * cs a y

/-- With no retained children the transition composite is its parent. -/
private theorem transitionComposite_empty {d : ℕ} (p : ComplexSpace d → ℂ)
    (cs : ℝ → ComplexSpace d → ℂ) (r : ComplexSpace d → ℂ) :
    transitionComposite p cs r ∅ = p := by
  funext y
  simp [transitionComposite]

/-- The jets of the transition composite at a point depend only on the jets of its
parent, exponent and children at that point. -/
private theorem jetEqAt_transitionComposite {d : ℕ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) {p p' r r' : ComplexSpace d → ℂ} {cs cs' : ℝ → ComplexSpace d → ℂ}
    {terms : Finset ℝ}
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) p U) (hp' : ContDiffOn ℝ (⊤ : ℕ∞) p' U)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r U) (hr' : ContDiffOn ℝ (⊤ : ℕ∞) r' U)
    (hc : ∀ a ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (cs a) U)
    (hc' : ∀ a ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (cs' a) U)
    {x : ComplexSpace d} (hx : x ∈ U)
    (hpe : JetEqAt p p' x) (hre : JetEqAt r r' x)
    (hce : ∀ a ∈ terms, JetEqAt (cs a) (cs' a) x) :
    JetEqAt (transitionComposite p cs r terms) (transitionComposite p' cs' r' terms) x := by
  have hE : JetEqAt (fun y => Complex.exp (r y)) (fun y => Complex.exp (r' y)) x :=
    jetEqAt_exp hU hr hr' hx hre
  have hEc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (r y)) U := hr.cexp
  have hEc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (r' y)) U := hr'.cexp
  have hW : ∀ a : ℝ, JetEqAt (fun y => Complex.exp (-(a : ℂ) * Complex.exp (r y)))
      (fun y => Complex.exp (-(a : ℂ) * Complex.exp (r' y))) x := by
    intro a
    exact jetEqAt_exp hU (ContDiffOn.mul contDiffOn_const hEc)
      (ContDiffOn.mul contDiffOn_const hEc') hx
      (jetEqAt_constMul hU hEc hEc' hx (-(a : ℂ)) hE)
  have hWc : ∀ a : ℝ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(a : ℂ) * Complex.exp (r y))) U :=
    fun a => ContDiffOn.cexp (ContDiffOn.mul contDiffOn_const hEc)
  have hWc' : ∀ a : ℝ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(a : ℂ) * Complex.exp (r' y))) U :=
    fun a => ContDiffOn.cexp (ContDiffOn.mul contDiffOn_const hEc')
  have hS : JetEqAt
      (fun y => ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r y)) * cs a y)
      (fun y => ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r' y)) * cs' a y) x :=
    jetEqAt_finsetSum hU terms hx
      (fun a ha => jetEqAt_mul hU (hWc a) (hWc' a) (hc a ha) (hc' a ha) hx (hW a) (hce a ha))
      (fun a ha => (hWc a).mul (hc a ha)) (fun a ha => (hWc' a).mul (hc' a ha))
  have hSc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r y)) * cs a y) U :=
    ContDiffOn.sum fun a ha => ContDiffOn.mul (hWc a) (hc a ha)
  have hSc' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (r' y)) * cs' a y) U :=
    ContDiffOn.sum fun a ha => ContDiffOn.mul (hWc' a) (hc' a ha)
  exact jetEqAt_sub hU hp hp' hSc hSc' hx hpe hS



/-! ## An evaluation of the transition formula from an evaluation of the core -/

section TransitionFormula

variable {C : PacketCore Tag F n b}

private theorem mem_atoms_sum {C : PacketCore Tag F n b} (a : PacketAtom C)
    (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

private theorem regular_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x ↔ _
    simp only [ih, List.mem_cons, forall_eq_or_imp]

private theorem packetFormula_eval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = _
    rw [ih]
    rfl

private theorem transition_eval_eq (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α l).eval v x =
      v (.raw sign ⟨j.castSucc, α⟩) x -
        ((l.map fun (a : ℝ) => Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (.raw sign (PacketLabel.child j α a)) x).sum) := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, packetFormula_eval_sum, List.map_map, Function.comp_def,
    neg_one_mul, sub_eq_add_neg]

private theorem transition_regular (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).RegularAt v x := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.RegularAt, regular_sum]

private theorem mem_atoms_transition_iff (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) (a : PacketAtom C) :
    a ∈ (PacketFormula.transition sign j α terms).atoms ↔
      a = .raw sign ⟨j.castSucc, α⟩ ∨
        ∃ γ ∈ terms, a = .logarithm sign j j ∨ a = .raw sign (PacketLabel.child j α γ) := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, mem_atoms_sum]

end TransitionFormula

/-- Independent jets agree on an open set where the functions agree. -/
private theorem cIJ_congr_on_open {d : ℕ} {f g : ComplexSpace d → ℂ}
    {O : Set (ComplexSpace d)} (hO : IsOpen O) (hfg : Set.EqOn f g O) :
    ∀ word : List (ComplexDerivativeSlot d),
      Set.EqOn (complexIndependentJet word f) (complexIndependentJet word g) O
  | [] => hfg
  | (j, b) :: rest => fun z hz => by
    have hev : complexIndependentJet rest f =ᶠ[nhds z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact cIJ_congr_on_open hO hfg rest hw
    show fderiv ℝ (complexIndependentJet rest f) z _ = fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

/-- Two representatives of one lifted function with the same tag have the same independent
jets at a point of both domains. -/
private theorem rep_jet_eq {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} {r s : g.Representative}
    (hrs : g.tag r = g.tag s) {x : ComplexSpace d} (hr : x ∈ g.domain r) (hs : x ∈ g.domain s)
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (g.value r) x = complexIndependentJet w (g.value s) x :=
  cIJ_congr_on_open ((g.domain_open r).inter (g.domain_open s)) (g.overlap r s hrs)
    w ⟨hr, hs⟩

/-- At a point of the domain of a lifted evaluation, its jets are those of a representative of
its lift that contains the point. -/
private theorem liftedEvaluation_rep_at {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (L : LiftedEvaluation g D input) {z : ℂ}
    (hz : z ∈ D) :
    ∃ r : g.Representative, input z ∈ g.domain r ∧ g.tag r = L.lift ∧
      ∀ word, L.jet word z = complexIndependentJet word (g.value r) (input z) := by
  obtain ⟨W, r, -, hzW, htag, hrep⟩ := L.locally_represented z hz
  exact ⟨r, (hrep z ⟨hzW, hz⟩).1, htag, fun word => (hrep z ⟨hzW, hz⟩).2 word⟩

/-- Tail evaluations along weakened tests have the same raw lifts, since those are fixed by the
lifts of the evaluation (`TailEvalOn.lift`, `TailEvalOn.terminal_lift`). -/
private theorem tailEval_raw_lift_eq {Tag : Type} {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {E₁ : PacketEvaluation C T₁} {E₂ : PacketEvaluation C T₂}
    (L₁ : TailEvalOn S V E₁) (L₂ : TailEvalOn S V E₂)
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

/-- Local formula of a transition of an evaluation whose parent, logarithm and retained children
have jets at a point equal to those of a composite `Pf - ∑ exp(-c exp(Rf)) Cf c` (with smooth
data near the point): the formula's jets at that point are the composite's. The representatives
are those of the evaluation's own atoms at the point. -/
private theorem transition_local_of_jets {C0 : PacketCore Tag F n b} {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} (E' : PacketEvaluation C0 T) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : Finset ℝ)
    (hparent : (T.geometry.room sign j).fringe ⊆ E'.domain sign ⟨j.castSucc, α⟩)
    (hchild : ∀ c ∈ terms, (T.geometry.room sign j).fringe ⊆
      E'.domain sign (PacketLabel.child j α c))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe)
    (Pf Rf : ComplexSpace (n + k) → ℂ) (Cf : ℝ → ComplexSpace (n + k) → ℂ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U) (hxU : T.input z ∈ U)
    (hPc : ContDiffOn ℝ (⊤ : ℕ∞) Pf U) (hRc : ContDiffOn ℝ (⊤ : ℕ∞) Rf U)
    (hCc : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (Cf c) U)
    (hpar : ∀ w, (E'.raw sign ⟨j.castSucc, α⟩).jet w z = complexIndependentJet w Pf (T.input z))
    (hlog : ∀ w, (E'.logarithm sign j j).jet w z = complexIndependentJet w Rf (T.input z))
    (hchl : ∀ c ∈ terms, ∀ w, (E'.raw sign (PacketLabel.child j α c)).jet w z =
      complexIndependentJet w (Cf c) (T.input z)) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (PacketFormula.transition sign j α terms.toList).atoms,
        ∃ r : a.function.Representative, a.function.tag r = (a.evaluation E').lift ∧
          W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, (PacketFormula.transition sign j α terms.toList).RegularAt v x) ∧
      ∀ word, complexIndependentJet word
          ((PacketFormula.transition sign j α terms.toList).eval v) (T.input z) =
        complexIndependentJet word (transitionComposite Pf Cf Rf terms) (T.input z) := by
  classical
  set f := PacketFormula.transition sign j α terms.toList with hf
  -- the atoms that are chosen: the logarithm and the atoms of the formula
  set A : List (PacketAtom C0) := PacketAtom.logarithm sign j j :: f.atoms with hA
  have hfA : ∀ a ∈ f.atoms, a ∈ A := fun a ha => List.mem_cons_of_mem _ ha
  -- every chosen atom has a representative at the point, with the atom's jets there
  have hatom : ∀ a ∈ A, ∃ r : a.function.Representative,
      T.input z ∈ a.function.domain r ∧ a.function.tag r = (a.evaluation E').lift ∧
      ∀ word, (a.evaluation E').jet word z =
        complexIndependentJet word (a.function.value r) (T.input z) := by
    intro a ha
    have hza : z ∈ a.domain E' := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hz.1
      rcases (mem_atoms_transition_iff sign j α terms.toList a).mp ha with rfl | ⟨c, hc, rfl | rfl⟩
      · exact hparent hz
      · exact hz.1
      · exact hchild c (Finset.mem_toList.mp hc) hz
    exact liftedEvaluation_rep_at (a.evaluation E') hza
  choose r hr using hatom
  let dom : PacketAtom C0 → Set (ComplexSpace (n + k)) := fun a =>
    if h : a ∈ A then a.function.domain (r a h) else Set.univ
  let v : PacketAtom C0 → ComplexSpace (n + k) → ℂ := fun a =>
    if h : a ∈ A then a.function.value (r a h) else fun _ => 0
  let W : Set (ComplexSpace (n + k)) := ⋂ a ∈ A.toFinset, dom a
  have hdom_open : ∀ a, IsOpen (dom a) := by
    intro a
    dsimp only [dom]
    split_ifs
    · exact a.function.domain_open _
    · exact isOpen_univ
  have hW : IsOpen W := isOpen_biInter_finset fun a _ => hdom_open a
  have hxW : T.input z ∈ W := by
    refine Set.mem_iInter₂.mpr fun a ha => ?_
    have ha' : a ∈ A := List.mem_toFinset.mp ha
    simp only [dom, dif_pos ha']
    exact (hr a ha').1
  have hWdom : ∀ a (ha : a ∈ A), W ⊆ a.function.domain (r a ha) := by
    intro a ha x hx
    have hx' := Set.mem_iInter₂.mp hx a (List.mem_toFinset.mpr ha)
    simpa only [dom, dif_pos ha] using hx'
  have hvW : ∀ a (ha : a ∈ A), Set.EqOn (v a) (a.function.value (r a ha)) W := by
    intro a ha x _
    simp only [v, dif_pos ha]
  have hvcij : ∀ a (ha : a ∈ A) (w : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet w (v a) (T.input z) = (a.evaluation E').jet w z := by
    intro a ha w
    rw [(hr a ha).2.2 w]
    exact cIJ_congr_on_open hW (hvW a ha) w hxW
  have hmemP : PacketAtom.raw sign ⟨j.castSucc, α⟩ ∈ A :=
    hfA _ ((mem_atoms_transition_iff sign j α terms.toList _).mpr (Or.inl rfl))
  have hmemL : PacketAtom.logarithm sign j j ∈ A := List.mem_cons_self
  have hmemC : ∀ c ∈ terms, PacketAtom.raw sign (PacketLabel.child j α c) ∈ A := fun c hc =>
    hfA _ ((mem_atoms_transition_iff sign j α terms.toList _).mpr
      (Or.inr ⟨c, Finset.mem_toList.mpr hc, Or.inr rfl⟩))
  refine ⟨W, v, hW, hxW, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨r a (hfA a ha), (hr a (hfA a ha)).2.1, hWdom a (hfA a ha), hvW a (hfA a ha)⟩
  · intro x _
    exact transition_regular v sign j α terms.toList x
  intro word
  -- jet agreement of the chosen atoms at the point
  have hxU' : T.input z ∈ W ∩ U := ⟨hxW, hxU⟩
  have hU' : IsOpen (W ∩ U) := hW.inter hU
  have hJp : JetEqAt (v (PacketAtom.raw sign ⟨j.castSucc, α⟩)) Pf (T.input z) :=
    fun w => by rw [hvcij _ hmemP w]; exact hpar w
  have hJL : JetEqAt (v (PacketAtom.logarithm sign j j)) Rf (T.input z) :=
    fun w => by rw [hvcij _ hmemL w]; exact hlog w
  have hJC : ∀ c ∈ terms, JetEqAt (fun y => v (PacketAtom.raw sign (PacketLabel.child j α c)) y)
      (Cf c) (T.input z) := fun c hc w => by
    show complexIndependentJet w (v (PacketAtom.raw sign (PacketLabel.child j α c))) _ = _
    rw [hvcij _ (hmemC c hc) w]
    exact hchl c hc w
  -- smoothness of the formula's atoms on the common open set
  have hcontr : ∀ a (ha : a ∈ A), ContDiffOn ℝ (⊤ : ℕ∞) (v a) (W ∩ U) := by
    intro a ha
    exact ((a.function.smooth (r a ha)).mono (fun x hx => hWdom a ha hx.1)).congr
      (fun x hx => hvW a ha hx.1)
  have hVpc := hcontr _ hmemP
  have hVLc := hcontr _ hmemL
  have hVCc : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => v (PacketAtom.raw sign (PacketLabel.child j α c)) y) (W ∩ U) := fun c hc =>
    hcontr _ (hmemC c hc)
  have hcomp := jetEqAt_transitionComposite (p := v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
    (p' := Pf) (r := v (PacketAtom.logarithm sign j j)) (r' := Rf)
    (cs := fun c y => v (PacketAtom.raw sign (PacketLabel.child j α c)) y) (cs' := Cf)
    (terms := terms) hU' hVpc (hPc.mono Set.inter_subset_right) hVLc
    (hRc.mono Set.inter_subset_right) hVCc (fun c hc => (hCc c hc).mono Set.inter_subset_right)
    hxU' hJp hJL hJC
  have hfe : f.eval v = transitionComposite (v (PacketAtom.raw sign ⟨j.castSucc, α⟩))
      (fun c y => v (PacketAtom.raw sign (PacketLabel.child j α c)) y)
      (v (PacketAtom.logarithm sign j j)) terms := by
    funext y
    rw [hf, transition_eval_eq]
    simp only [transitionComposite]
    congr 1
    exact Finset.sum_map_toList _ _
  rw [hfe]
  exact hcomp word

/-- A sum over a finset, written over its subtype, equals the sum over the finset when the
summands agree. -/
private theorem sum_subtype_eq_finset {s : Finset ℝ} {β : Type} [AddCommMonoid β]
    (F : s → β) (G : ℝ → β) (hFG : ∀ a : s, F a = G a) :
    ∑ a : s, F a = ∑ c ∈ s, G c := by
  rw [← Finset.sum_coe_sort s G]
  exact Finset.sum_congr rfl fun a _ => hFG a

/-- The normalization formula evaluates to the exponential of the weighted logarithms. -/
private theorem normalization_eval_eq {C0 : PacketCore Tag F n b}
    (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ) (sign : Bool) (j : Fin m) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν : PacketFormula C0).eval v x =
      Complex.exp (∑ l : Fin m, (ν l : ℂ) * Complex.exp (v (.logarithm sign j l) x)) := by
  simp only [PacketFormula.normalization, PacketFormula.eval, packetFormula_eval_sum,
    List.map_ofFn, List.sum_ofFn, PacketFormula.eval]
  rfl

/-- The atoms of the normalization formula are logarithms of the band. -/
private theorem normalization_atom_mem {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (a : PacketAtom C0)
    (ha : a ∈ (PacketFormula.normalization sign j ν : PacketFormula C0).atoms) :
    a ∈ List.ofFn (fun l : Fin m => PacketAtom.logarithm sign j l) := by
  simp only [PacketFormula.normalization, PacketFormula.atoms] at ha
  obtain ⟨g, hg, hag⟩ := (mem_atoms_sum a _).mp ha
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hg
  simp only [PacketFormula.atoms, List.mem_singleton, List.nil_append, List.append_nil] at hag
  subst hag
  exact List.mem_ofFn.mpr ⟨l, rfl⟩

/-- The jets of the normalization formula at a point depend only on the jets of its logarithms. -/
private theorem normalization_jetEqAt {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {L L' : Fin m → ComplexSpace d → ℂ} (ν : Fin m → ℝ) {x : ComplexSpace d} (hx : x ∈ U)
    (hL : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (L l) U) (hL' : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (L' l) U)
    (h : ∀ l, JetEqAt (L l) (L' l) x) :
    JetEqAt (fun y => Complex.exp (∑ l : Fin m, (ν l : ℂ) * Complex.exp (L l y)))
      (fun y => Complex.exp (∑ l : Fin m, (ν l : ℂ) * Complex.exp (L' l y))) x := by
  have hE : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (L l y)) U := fun l => (hL l).cexp
  have hE' : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (L' l y)) U :=
    fun l => (hL' l).cexp
  have hT : ∀ l, JetEqAt (fun y => (ν l : ℂ) * Complex.exp (L l y))
      (fun y => (ν l : ℂ) * Complex.exp (L' l y)) x := fun l =>
    jetEqAt_constMul hU (hE l) (hE' l) hx (ν l) (jetEqAt_exp hU (hL l) (hL' l) hx (h l))
  have hS : JetEqAt (fun y => ∑ l ∈ (Finset.univ : Finset (Fin m)), (ν l : ℂ) * Complex.exp (L l y))
      (fun y => ∑ l ∈ (Finset.univ : Finset (Fin m)), (ν l : ℂ) * Complex.exp (L' l y)) x :=
    jetEqAt_finsetSum hU Finset.univ hx (fun l _ => hT l)
      (fun l _ => contDiffOn_const.mul (hE l)) (fun l _ => contDiffOn_const.mul (hE' l))
  have hSc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ l : Fin m, (ν l : ℂ) * Complex.exp (L l y)) U :=
    ContDiffOn.sum fun l _ => contDiffOn_const.mul (hE l)
  have hSc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ l : Fin m, (ν l : ℂ) * Complex.exp (L' l y)) U :=
    ContDiffOn.sum fun l _ => contDiffOn_const.mul (hE' l)
  exact jetEqAt_exp hU hSc hSc' hx hS

/-- Each logarithm of the band is an atom of the normalization formula. -/
private theorem logarithm_mem_normalization {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (ν : Space m) (l : Fin m) :
    (PacketAtom.logarithm sign j l : PacketAtom C0) ∈
      (PacketFormula.normalization sign j ν : PacketFormula C0).atoms := by
  simp only [PacketFormula.normalization, PacketFormula.atoms]
  refine (mem_atoms_sum _ _).mpr ⟨_, List.mem_ofFn.mpr ⟨l, rfl⟩, ?_⟩
  simp [PacketFormula.atoms]

/-- Local formula of the normalization of an evaluation whose logarithms have jets at a point
equal to those of smooth functions `Rf l` near it. -/
private theorem normalization_local_of_jets {C0 : PacketCore Tag F n b}
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'} (E' : PacketEvaluation C0 T)
    (sign : Bool) (j : Fin m) (ν : Space m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (Rf : Fin m → ComplexSpace (n + k) → ℂ) (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : T.input z ∈ U) (hRc : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (Rf l) U)
    (hJ : ∀ l w, (E'.logarithm sign j l).jet w z = complexIndependentJet w (Rf l) (T.input z)) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (PacketFormula.normalization sign j ν : PacketFormula C0).atoms,
        ∃ r : a.function.Representative, a.function.tag r = (a.evaluation E').lift ∧
          W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, (PacketFormula.normalization sign j ν : PacketFormula C0).RegularAt v x) ∧
      ∀ word, complexIndependentJet word
          ((PacketFormula.normalization sign j ν : PacketFormula C0).eval v) (T.input z) =
        complexIndependentJet word (fun y => Complex.exp (∑ l : Fin m,
          (ν l : ℂ) * Complex.exp (Rf l y))) (T.input z) := by
  classical
  let A : List (PacketAtom C0) := List.ofFn (fun l : Fin m => PacketAtom.logarithm sign j l)
  have hfA : ∀ a ∈ (PacketFormula.normalization sign j ν : PacketFormula C0).atoms, a ∈ A :=
    fun a ha => normalization_atom_mem sign j ν a ha
  have hatom : ∀ a ∈ A, ∃ r : a.function.Representative,
      T.input z ∈ a.function.domain r ∧ a.function.tag r = (a.evaluation E').lift ∧
      ∀ w, (a.evaluation E').jet w z = complexIndependentJet w (a.function.value r) (T.input z) := by
    intro a ha
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
    exact liftedEvaluation_rep_at (E'.logarithm sign j l) hz
  choose r hr using hatom
  let dom : PacketAtom C0 → Set (ComplexSpace (n + k)) := fun a =>
    if h : a ∈ A then a.function.domain (r a h) else Set.univ
  let v : PacketAtom C0 → ComplexSpace (n + k) → ℂ := fun a =>
    if h : a ∈ A then a.function.value (r a h) else fun _ => 0
  let W : Set (ComplexSpace (n + k)) := ⋂ a ∈ A.toFinset, dom a
  have hdom_open : ∀ a, IsOpen (dom a) := by
    intro a
    dsimp only [dom]
    split_ifs
    · exact a.function.domain_open _
    · exact isOpen_univ
  have hW : IsOpen W := isOpen_biInter_finset fun a _ => hdom_open a
  have hxW : T.input z ∈ W := by
    refine Set.mem_iInter₂.mpr fun a ha => ?_
    have ha' : a ∈ A := List.mem_toFinset.mp ha
    simp only [dom, dif_pos ha']
    exact (hr a ha').1
  have hWdom : ∀ a (ha : a ∈ A), W ⊆ a.function.domain (r a ha) := by
    intro a ha x hx
    have hx' := Set.mem_iInter₂.mp hx a (List.mem_toFinset.mpr ha)
    simpa only [dom, dif_pos ha] using hx'
  have hvW : ∀ a (ha : a ∈ A), Set.EqOn (v a) (a.function.value (r a ha)) W := by
    intro a ha x _
    simp only [v, dif_pos ha]
  have hvcij : ∀ a (ha : a ∈ A) (w : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet w (v a) (T.input z) = (a.evaluation E').jet w z := by
    intro a ha w
    rw [(hr a ha).2.2 w]
    exact cIJ_congr_on_open hW (hvW a ha) w hxW
  have hcontr : ∀ a (ha : a ∈ A), ContDiffOn ℝ (⊤ : ℕ∞) (v a) (W ∩ U) := by
    intro a ha
    exact ((a.function.smooth (r a ha)).mono (fun x hx => hWdom a ha hx.1)).congr
      (fun x hx => hvW a ha hx.1)
  refine ⟨W, v, hW, hxW, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨r a (hfA a ha), (hr a (hfA a ha)).2.1, hWdom a (hfA a ha), hvW a (hfA a ha)⟩
  · intro x _
    simp [PacketFormula.normalization, PacketFormula.RegularAt, regular_sum]
  intro word
  have hxU' : T.input z ∈ W ∩ U := ⟨hxW, hxU⟩
  have hJl : ∀ l : Fin m, JetEqAt (v (PacketAtom.logarithm sign j l)) (Rf l) (T.input z) :=
    fun l w => by
      rw [hvcij _ (List.mem_ofFn.mpr ⟨l, rfl⟩) w]
      exact hJ l w
  have hfun : (PacketFormula.normalization sign j ν : PacketFormula C0).eval v =
      fun y => Complex.exp (∑ l : Fin m, (ν l : ℂ) * Complex.exp (v (.logarithm sign j l) y)) :=
    funext fun y => normalization_eval_eq v sign j ν y
  rw [hfun]
  exact normalization_jetEqAt (L := fun l y => v (PacketAtom.logarithm sign j l) y) (L' := Rf)
    (hW.inter hU) ν hxU' (fun l => hcontr _ (List.mem_ofFn.mpr ⟨l, rfl⟩))
    (fun l => (hRc l).mono Set.inter_subset_right) hJl word

/-- The retained-truncation composite formula `atom pA - ∑ exp(-a exp(log)) * atom (cA a)`. -/
private def compositeFormula {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) : PacketFormula C0 :=
  PacketFormula.sub (.atom pA) (PacketFormula.sum (terms.map (fun a : ℝ => .mul
    (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign j j)))))
    (.atom (cA a)))))

/-- Evaluation of the composite formula is the parent minus the weighted children. -/
private theorem compositeFormula_eval_eq {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ)
    (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (compositeFormula sign j pA cA terms).eval v x = v pA x -
      ((terms.map fun (a : ℝ) => Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (cA a) x).sum) := by
  simp only [compositeFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval,
    packetFormula_eval_sum, List.map_map, Function.comp_def, neg_one_mul, sub_eq_add_neg]

/-- The atoms of the composite formula are the parent, the logarithm and the children. -/
private theorem compositeFormula_atoms_mem {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) (a : PacketAtom C0)
    (ha : a ∈ (compositeFormula sign j pA cA terms).atoms) :
    a = pA ∨ a = .logarithm sign j j ∨ ∃ c ∈ terms, a = cA c := by
  have hs : a ∈ (PacketFormula.atom pA).atoms ++ (PacketFormula.sum (terms.map (fun c : ℝ =>
      PacketFormula.mul (.exp (.mul (.constant (-(c : ℂ))) (.exp (.atom (.logarithm sign j j)))))
        (.atom (cA c))))).atoms := by
    have h := ha
    unfold compositeFormula PacketFormula.sub PacketFormula.neg at h
    simpa [PacketFormula.atoms] using h
  rcases List.mem_append.mp hs with h1 | h2
  · exact Or.inl (by simpa [PacketFormula.atoms] using h1)
  · obtain ⟨g, hg, hag⟩ := (mem_atoms_sum a _).mp h2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    have h3 : a = .logarithm sign j j ∨ a = cA c := by simpa [PacketFormula.atoms] using hag
    rcases h3 with h3 | h3
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨c, hc, h3⟩)

/-- The regularity of the composite formula is unconditional. -/
private theorem compositeFormula_regular {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ)
    (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (compositeFormula sign j pA cA terms).RegularAt v x := by
  simp [compositeFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.RegularAt,
    regular_sum]

/-- Local formula of a composite transition formula `pA - ∑ exp(-a exp(log)) cA a` of an
evaluation, when the parent, logarithm and children have jets at a point equal to those of a
composite of smooth functions near it. -/
private theorem composite_local_of_jets {C0 : PacketCore Tag F n b} {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} (E' : PacketEvaluation C0 T) (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : Finset ℝ)
    {z : ℂ} (hparent : z ∈ pA.domain E')
    (hchild : ∀ c ∈ terms, z ∈ (cA c).domain E')
    (hz : z ∈ (T.geometry.room sign j).fringe)
    (Pf Rf : ComplexSpace (n + k) → ℂ) (Cf : ℝ → ComplexSpace (n + k) → ℂ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U) (hxU : T.input z ∈ U)
    (hPc : ContDiffOn ℝ (⊤ : ℕ∞) Pf U) (hRc : ContDiffOn ℝ (⊤ : ℕ∞) Rf U)
    (hCc : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (Cf c) U)
    (hpar : ∀ w, (pA.evaluation E').jet w z = complexIndependentJet w Pf (T.input z))
    (hlog : ∀ w, (E'.logarithm sign j j).jet w z = complexIndependentJet w Rf (T.input z))
    (hchl : ∀ c ∈ terms, ∀ w, ((cA c).evaluation E').jet w z =
      complexIndependentJet w (Cf c) (T.input z)) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (compositeFormula sign j pA cA terms.toList).atoms,
        ∃ r : a.function.Representative, a.function.tag r = (a.evaluation E').lift ∧
          W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, (compositeFormula sign j pA cA terms.toList).RegularAt v x) ∧
      ∀ word, complexIndependentJet word
          ((compositeFormula sign j pA cA terms.toList).eval v) (T.input z) =
        complexIndependentJet word (transitionComposite Pf Cf Rf terms) (T.input z) := by
  classical
  -- the chosen atoms: the parent, the logarithm and the children
  let A : List (PacketAtom C0) := pA :: PacketAtom.logarithm sign j j ::
    terms.toList.map cA
  have hfA : ∀ a ∈ (compositeFormula sign j pA cA terms.toList).atoms, a ∈ A := by
    intro a ha
    rcases compositeFormula_atoms_mem sign j pA cA terms.toList a ha with rfl | rfl | ⟨c, hc, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
  have hatom : ∀ a ∈ A, ∃ r : a.function.Representative,
      T.input z ∈ a.function.domain r ∧ a.function.tag r = (a.evaluation E').lift ∧
      ∀ word, (a.evaluation E').jet word z =
        complexIndependentJet word (a.function.value r) (T.input z) := by
    intro a ha
    have hza : z ∈ a.domain E' := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hparent
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hz.1
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact hchild c (Finset.mem_toList.mp hc)
    exact liftedEvaluation_rep_at (a.evaluation E') hza
  choose r hr using hatom
  let dom : PacketAtom C0 → Set (ComplexSpace (n + k)) := fun a =>
    if h : a ∈ A then a.function.domain (r a h) else Set.univ
  let v : PacketAtom C0 → ComplexSpace (n + k) → ℂ := fun a =>
    if h : a ∈ A then a.function.value (r a h) else fun _ => 0
  let W : Set (ComplexSpace (n + k)) := ⋂ a ∈ A.toFinset, dom a
  have hdom_open : ∀ a, IsOpen (dom a) := by
    intro a
    dsimp only [dom]
    split_ifs
    · exact a.function.domain_open _
    · exact isOpen_univ
  have hW : IsOpen W := isOpen_biInter_finset fun a _ => hdom_open a
  have hxW : T.input z ∈ W := by
    refine Set.mem_iInter₂.mpr fun a ha => ?_
    have ha' : a ∈ A := List.mem_toFinset.mp ha
    simp only [dom, dif_pos ha']
    exact (hr a ha').1
  have hWdom : ∀ a (ha : a ∈ A), W ⊆ a.function.domain (r a ha) := by
    intro a ha x hx
    have hx' := Set.mem_iInter₂.mp hx a (List.mem_toFinset.mpr ha)
    simpa only [dom, dif_pos ha] using hx'
  have hvW : ∀ a (ha : a ∈ A), Set.EqOn (v a) (a.function.value (r a ha)) W := by
    intro a ha x _
    simp only [v, dif_pos ha]
  have hvcij : ∀ a (ha : a ∈ A) (w : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet w (v a) (T.input z) = (a.evaluation E').jet w z := by
    intro a ha w
    rw [(hr a ha).2.2 w]
    exact cIJ_congr_on_open hW (hvW a ha) w hxW
  have hmemP : pA ∈ A := List.mem_cons_self
  have hmemL : PacketAtom.logarithm sign j j ∈ A := List.mem_cons_of_mem _ List.mem_cons_self
  have hmemC : ∀ c ∈ terms, cA c ∈ A := fun c hc =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.mpr hc)))
  have hcontr : ∀ a (ha : a ∈ A), ContDiffOn ℝ (⊤ : ℕ∞) (v a) (W ∩ U) := by
    intro a ha
    exact ((a.function.smooth (r a ha)).mono (fun x hx => hWdom a ha hx.1)).congr
      (fun x hx => hvW a ha hx.1)
  refine ⟨W, v, hW, hxW, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨r a (hfA a ha), (hr a (hfA a ha)).2.1, hWdom a (hfA a ha), hvW a (hfA a ha)⟩
  · intro x _
    exact compositeFormula_regular sign j pA cA terms.toList v x
  intro word
  have hxU' : T.input z ∈ W ∩ U := ⟨hxW, hxU⟩
  have hU' : IsOpen (W ∩ U) := hW.inter hU
  have hJp : JetEqAt (v pA) Pf (T.input z) :=
    fun w => by rw [hvcij _ hmemP w]; exact hpar w
  have hJL : JetEqAt (v (PacketAtom.logarithm sign j j)) Rf (T.input z) :=
    fun w => by rw [hvcij _ hmemL w]; exact hlog w
  have hJC : ∀ c ∈ terms, JetEqAt (fun y => v (cA c) y) (Cf c) (T.input z) := fun c hc w => by
    show complexIndependentJet w (v (cA c)) _ = _
    rw [hvcij _ (hmemC c hc) w]
    exact hchl c hc w
  have hVpc := hcontr _ hmemP
  have hVLc := hcontr _ hmemL
  have hVCc : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => v (cA c) y) (W ∩ U) := fun c hc =>
    hcontr _ (hmemC c hc)
  have hcomp := jetEqAt_transitionComposite (p := v pA) (p' := Pf)
    (r := v (PacketAtom.logarithm sign j j)) (r' := Rf)
    (cs := fun c y => v (cA c) y) (cs' := Cf)
    (terms := terms) hU' hVpc (hPc.mono Set.inter_subset_right) hVLc
    (hRc.mono Set.inter_subset_right) hVCc (fun c hc => (hCc c hc).mono Set.inter_subset_right)
    hxU' hJp hJL hJC
  have hfe : (compositeFormula sign j pA cA terms.toList).eval v =
      transitionComposite (v pA) (fun c y => v (cA c) y) (v (PacketAtom.logarithm sign j j)) terms := by
    funext y
    rw [compositeFormula_eval_eq]
    simp only [transitionComposite]
    congr 1
    exact Finset.sum_map_toList _ _
  rw [hfe]
  exact hcomp word

/-- The parent, the logarithm and a child are atoms of the composite formula. -/
private theorem compositeFormula_mem_parent {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) :
    pA ∈ (compositeFormula sign j pA cA terms).atoms := by
  unfold compositeFormula PacketFormula.sub PacketFormula.neg
  simp [PacketFormula.atoms]

private theorem compositeFormula_mem_log {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) (c : ℝ) (hc : c ∈ terms) :
    (PacketAtom.logarithm sign j j : PacketAtom C0) ∈
      (compositeFormula sign j pA cA terms).atoms := by
  unfold compositeFormula PacketFormula.sub PacketFormula.neg
  refine List.mem_append_right _ ?_
  refine (mem_atoms_sum _ _).mpr ⟨_, List.mem_map_of_mem hc, ?_⟩
  simp [PacketFormula.atoms]

private theorem compositeFormula_mem_child {C0 : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : List ℝ) (c : ℝ) (hc : c ∈ terms) :
    cA c ∈ (compositeFormula sign j pA cA terms).atoms := by
  unfold compositeFormula PacketFormula.sub PacketFormula.neg
  refine List.mem_append_right _ ?_
  refine (mem_atoms_sum _ _).mpr ⟨_, List.mem_map_of_mem hc, ?_⟩
  simp [PacketFormula.atoms]

/-- The composite formula's evaluation is the composite of its valuations. -/
private theorem compositeFormula_eval_transitionComposite {C0 : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (pA : PacketAtom C0) (cA : ℝ → PacketAtom C0) (terms : Finset ℝ)
    (v : PacketAtom C0 → ComplexSpace (n + k) → ℂ) :
    (compositeFormula sign j pA cA terms.toList).eval v =
      transitionComposite (v pA) (fun c y => v (cA c) y)
        (v (PacketAtom.logarithm sign j j)) terms := by
  funext y
  rw [compositeFormula_eval_eq]
  simp only [transitionComposite]
  congr 1
  exact Finset.sum_map_toList _ _

/-- The output evaluation has the packet evaluation's background raw domains, at every label. -/
private theorem derivOutputBackgroundRawDomain_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) (core : PacketCore Tag F n b)
    (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (i : ι) (l : Fin m) (sign : Bool)
    (α : PacketLabel m) :
    (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).backgroundRawDomain l sign α =
      (E_base i).backgroundRawDomain l sign α :=
  (hspec.2.2.1 R O hPO (A_base.test i) (E_base i) l sign α).1

/-- Two lifted evaluations with the same jets on an open set have the same lifted defect at each
point of that set. -/
private theorem liftedDefect_congr_room {Tag : Type} {d : ℕ} {g₁ g₂ : LiftedFunction Tag d}
    {D₁ D₂ : Set ℂ} {I₁ I₂ : ℂ → ComplexSpace d}
    (V₁ : LiftedEvaluation g₁ D₁ I₁) (V₂ : LiftedEvaluation g₂ D₂ I₂)
    (word : List (ComplexDerivativeSlot d)) (dir : DefectDirection d)
    (U : Set ℂ) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hjet : ∀ w, ∀ y ∈ U, V₁.jet w y = V₂.jet w y) :
    liftedDefect V₁ word dir z = liftedDefect V₂ word dir z := by
  cases dir with
  | independent j => simp only [liftedDefect, hjet _ z hz]
  | path =>
    simp only [liftedDefect]
    have hev : V₁.jet word =ᶠ[nhds z] V₂.jet word := by
      filter_upwards [hU.mem_nhds hz] with y hy using hjet word y hy
    rw [hev.fderiv_eq]

/-- Join costs are nonnegative at every point of a band room, for every band `l`. -/
private theorem joinCost_nonneg_on_room {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (j l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    0 ≤ T.path.joinCost l z.re := by
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hlog := T.geometry.reference_positive sign j l z.re hstart
  have hrate := (T.geometry.real_rate_bounds sign j l z.re hstart).1
  have hrate_pos : 0 < T.path.rate l z.re :=
    lt_of_lt_of_le (div_pos (lt_trans zero_lt_one hlog) T.geometry.constant_positive) hrate
  exact (div_pos (Real.exp_pos _) hrate_pos).le

/-- The sum of an absolute value and a logarithmic size is nonnegative. -/
private theorem abs_add_logPlusNorm_nonneg (a : ℝ) (x : ℂ) : 0 ≤ |a| + logPlusNorm x :=
  add_nonneg (abs_nonneg a) (Real.log_nonneg (le_max_left _ _))

/-- A cutoff mechanism of the derivative core is the transport of a cutoff mechanism of the packet,
with its rule cast back along the cutoff identification. -/
private theorem sourceMechanismCast_cutoff {C : PacketCore Tag F n b}
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff) {j : Fin m}
    (mec : SourceMechanism C j) {c : core.Cutoff}
    (h : ∃ r hr hd hl cos hc, sourceMechanismCast core hcut mec =
      SourceMechanism.cutoff c r hr hd hl cos hc) :
    ∃ r' hr' hd' hl' cos' hc',
      mec = SourceMechanism.cutoff (cast hcut c) r' hr' hd' hl' cos' hc' := by
  obtain ⟨r, hr, hd, hl, cos, hc, hmech⟩ := h
  cases mec with
  | cutoff rule node earlier dependent child_later cosineNode later =>
      dsimp only [sourceMechanismCast] at hmech
      cases hmech
      exact ⟨_, _, _, _, _, _, by rw [cast_cast_symm]⟩
  | join node earlier =>
      dsimp only [sourceMechanismCast] at hmech
      cases hmech

/-- The output loss bound `M (a U) + (M lc + lo)` dominates the packet bound `a U + lc` whenever the
latter is nonnegative, with `1 ≤ M` and `0 ≤ lo`. -/
private theorem loss_scaled_le {a U lc lo M : ℝ} (hX : 0 ≤ a * U + lc) (hlo : 0 ≤ lo)
    (hM : 1 ≤ M) : a * U + lc ≤ M * (a * U) + (M * lc + lo) := by
  nlinarith [mul_nonneg hX (sub_nonneg.2 hM)]

/-- The tail bound `lf (a U + lc) + lo` is dominated by the output bound when `lf ≤ M`. -/
private theorem loss_tail_le {a U lc lo lf M : ℝ} (hX : 0 ≤ a * U + lc) (hlo : 0 ≤ lo)
    (hlf : lf ≤ M) (hM : 1 ≤ M) :
    lf * (a * U + lc) + lo ≤ M * (a * U) + (M * lc + lo) := by
  nlinarith [mul_le_mul_of_nonneg_right hlf hX, mul_nonneg hX (sub_nonneg.2 hM)]

set_option maxHeartbeats 20000000 in
/-- Complete differentiated bounds using the supplied fixed sources themselves.
The fixed source data, weight, uniform bounds and reserve remain attached to
this output before any weaker existence statement is projected.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–489. -/
theorem derivBoundsTransport_retaining_fixedSourceData {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev) (stable : TailBackstepStable T')

    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (ι : Type) (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B : DifferentiatedPacketBounds A_base E_base)
    (TB : Hilbert16.OwningSymbols.TailBoundsOn
      (tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)) T'.atlas A_base E_base B
      (fun i => T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)))
    (W : DerivFixedSourceOutput ((rootPrepare_refines hm T' R).trans hPO)
      A_base E_base B core hcut
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i)))
    (hprecision : W.uniform.joinPrecision = B.joinPrecision) :
    ∃ B' : DifferentiatedPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right
        ((rootPrepare_refines hm T' R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i)),
      (PreparedBoundsOutput B B' ∧
        (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
          sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
          (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
            (B.background_transition l sign j t
              (((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff)) ∧
      B'.toUniformPacketBounds = W.uniform ∧ B'.joinReserve = W.fixed.joinReserve ∧
      HEq B'.fixedSourceLossData W.fixed ∧ B'.joinWeight = W.fixed.joinWeight
 := by
  classical
  -- the output request, its refinement of `O`, and the output evaluations
  have hRO : R.Refines O := (rootPrepare_refines hm T' R).trans hPO
  have hOv : (R.overlay O).Refines O := PacketRequest.overlay_refines_right hRO
  have hlab : R.labels ⊆ O.labels := hRO.1
  have hder : R.derivatives ⊆ O.derivatives := hRO.2.2.1
  have huse : ∀ u ∈ R.domainUses, u ∈ O.domainUses := hRO.2.2.2.1
  have htr : ∀ t ∈ R.transitions, t ∈ O.transitions := hRO.2.2.2.2.2.2.1
  have hReadyB : ∀ {Pth : FreePath F} {u : ℝ},
      W.uniform.threshold.Ready Pth u → B.threshold.Ready Pth u :=
    fun h e he => h e (W.threshold_mem e he)
  have toBase {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
      (hz : z ∈ ((A_base.test i).weaken hOv).admittedRegion W.uniform.threshold sign j .fringe) :
      z ∈ (A_base.test i).admittedRegion B.threshold sign j .fringe :=
    ⟨(A_base.test i).weaken_fringe_subset hOv hz.1, hz.2.1, hReadyB hz.2.2⟩
  have hM1 : (1 : ℝ) ≤ max TB.lossFactor 1 := le_max_right _ _
  have hlo : 0 ≤ TB.lossOffset := TB.lossOffset_nonnegative
  have hraw := derivRawLossTransport hm T' core hcut ev hspec hdom stable hPO A_base E_base B
    TB.toTailLabelBoundsOn
  have hjoin := derivJoinLossTransport hm T' core hcut ev hspec hdom stable hPO A_base E_base B
    TB.toTailLabelBoundsOn
  let B' : DifferentiatedPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right hRO) rfl)
      (fun i => preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)) := {
    toUniformPacketBounds := W.uniform
    fixedSourceLossData := W.fixed
    sourceLossEvent := derivFixedSourceLossEvent_of_transport hRO B hcut _ W
      (max TB.lossFactor 1) TB.lossOffset hM1 hlo
      (fun i l sign α =>
        derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO A_base E_base i l sign α)
      (fun i l sign α word z =>
        derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign α word z)
      (fun i sign j l word z =>
        derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j l word z)
      (fun i c word z =>
        (hspec.2.2.2.2 R O hPO (A_base.test i) (E_base i) c).2 word z)
      hraw hjoin
    background_transition := by
      intro l sign j t ht matchAt
      have htO : t ∈ O.transitions := htr t ht
      have Bt := B.background_transition l sign j t htO matchAt
      have htree : (core.backgroundAtlas l).tree = (C.backgroundAtlas l).tree := by
        rw [hbatlas]
      refine
        { truncation :=
            { cutoff := Bt.truncation.cutoff
              deeper := Bt.truncation.deeper
              terms := Bt.truncation.terms
              exact_terms := fun a => by
                rw [htree]
                exact Bt.truncation.exact_terms a }
          cutoff_positive := Bt.cutoff_positive
          truncation_terms := Bt.truncation_terms
          evaluation := fun i => {
            atom_domains := ?_
            jet := (Bt.evaluation i).jet
            local_formula := ?_ }
          estimate := fun i word hw z hz => le_trans
            (Bt.estimate i word (hder hw) z (toBase (i := i) (sign := sign) (j := j) hz))
            (mul_le_mul_of_nonneg_right W.constant_ge (Real.exp_pos _).le)
          zero_child := ?_ }
      · -- atom domains: the parent and the logarithm live on the room; the children are the
        -- base evaluation's background raws, whose domains the prepared evaluation keeps
        intro a ha
        have ha' : a ∈ (compositeFormula sign j (PacketAtom.background sign j l)
            (fun c => PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c))
            Bt.truncation.terms.toList).atoms := ha
        rcases compositeFormula_atoms_mem sign j _ _ _ a ha' with rfl | rfl | ⟨c, hc, rfl⟩
        · intro z hz
          exact hz.1.1
        · intro z hz
          exact hz.1.1
        · intro z hz
          have hzB := toBase (i := i) (sign := sign) (j := j) hz
          have hz0 := (Bt.evaluation i).atom_domains _ (compositeFormula_mem_child (C0 := C) sign j
            (PacketAtom.background sign j l) (fun c => PacketAtom.backgroundRaw l sign
              (PacketLabel.child j 0 c)) _ c hc) hzB
          have hbd : (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i)).backgroundRawDomain l sign (PacketLabel.child j 0 c) =
              (E_base i).backgroundRawDomain l sign (PacketLabel.child j 0 c) :=
            (hspec.2.2.1 R O hPO (A_base.test i) (E_base i) l sign
              (PacketLabel.child j 0 c)).1
          show z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
            (E_base i)).backgroundRawDomain l sign (PacketLabel.child j 0 c)
          rw [hbd]
          exact hz0
      · intro z hz
        have hzB := toBase (i := i) (sign := sign) (j := j) hz
        obtain ⟨W, vC, hWo, hxW, hat, -, hjet⟩ := (Bt.evaluation i).local_formula z hzB
        have hzR : z ∈ ((A_base.test i).geometry.room sign j).domain := hzB.1.1
        have hzc : ∀ c ∈ Bt.truncation.terms,
            z ∈ (E_base i).backgroundRawDomain l sign (PacketLabel.child j 0 c) := fun c hc =>
          (Bt.evaluation i).atom_domains _ (compositeFormula_mem_child (C0 := C) sign j
            (PacketAtom.background sign j l) (fun c => PacketAtom.backgroundRaw l sign
              (PacketLabel.child j 0 c)) _ c (Finset.mem_toList.mpr hc)) hzB
        -- base representatives of the parent and of the children, matched with the formula
        obtain ⟨rCp, hpT, hpS, hpE⟩ := hat _ (compositeFormula_mem_parent (C0 := C) sign j
          (PacketAtom.background sign j l) (fun c => PacketAtom.backgroundRaw l sign
            (PacketLabel.child j 0 c)) _)
        have hCc := fun c (hc : c ∈ Bt.truncation.terms) => hat _
          (compositeFormula_mem_child (C0 := C) sign j (PacketAtom.background sign j l)
            (fun c => PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c)) _ c
            (Finset.mem_toList.mpr hc))
        choose rCc hrCct hrCcs hrCce using hCc
        -- base evaluation representatives at the point
        obtain ⟨rEp, hrEp, htEp, hjEp⟩ := liftedEvaluation_rep_at
          ((E_base i).background sign j l) hzR
        obtain ⟨rEl, hrEl, htEl, hjEl⟩ := liftedEvaluation_rep_at
          ((E_base i).logarithm sign j j) hzR
        have hEc := fun c (hc : c ∈ Bt.truncation.terms) => liftedEvaluation_rep_at
          ((E_base i).backgroundRaw l sign (PacketLabel.child j 0 c)) (hzc c hc)
        choose rEc hrEin hrEt hrEj using hEc
        have hpar : ∀ w, ((PacketAtom.background sign j l : PacketAtom core).evaluation
            (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i))).jet w z = complexIndependentJet w (vC (PacketAtom.background sign j l))
              ((A_base.test i).input z) := fun w =>
          ((derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j l w z).trans
            ((hjEp w).trans (rep_jet_eq (htEp.trans hpT.symm) hrEp (hpS hxW) w))).trans
            (cIJ_congr_on_open hWo hpE w hxW).symm
        have hlog : ∀ w, ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
            (E_base i)).logarithm sign j j).jet w z = complexIndependentJet w
              (fun y => (C.logarithm sign j j).value rEl y) ((A_base.test i).input z) := fun w =>
          (derivOutputLogarithm_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j j w z).trans
            (hjEl w)
        have hchl : ∀ c ∈ Bt.truncation.terms, ∀ w,
            ((PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c) : PacketAtom core).evaluation
              (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
                (E_base i))).jet w z = complexIndependentJet w
              (fun y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c)) y)
              ((A_base.test i).input z) := fun c hc w =>
          ((derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
            (PacketLabel.child j 0 c) w z).trans ((hrEj c hc w).trans
              (rep_jet_eq ((hrEt c hc).trans (hrCct c hc).symm) (hrEin c hc) (hrCcs c hc hxW) w))).trans
            (cIJ_congr_on_open hWo (hrCce c hc) w hxW).symm
        -- smoothness on the open set where the parent, the logarithm and the children are represented
        let U : Set (ComplexSpace (n + k)) := W ∩ (C.logarithm sign j j).domain rEl
        have hU : IsOpen U := hWo.inter ((C.logarithm sign j j).domain_open rEl)
        have hxU : (A_base.test i).input z ∈ U := ⟨hxW, hrEl⟩
        have hPc : ContDiffOn ℝ (⊤ : ℕ∞) (vC (PacketAtom.background sign j l)) U :=
          (((PacketAtom.background sign j l : PacketAtom C).function.smooth rCp).mono
            (fun y hy => hpS hy.1)).congr (fun y hy => hpE hy.1)
        have hRc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (C.logarithm sign j j).value rEl y) U :=
          ((C.logarithm sign j j).smooth rEl).mono (fun y hy => hy.2)
        have hCc' : ∀ c ∈ Bt.truncation.terms, ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c)) y) U :=
          fun c hc => (((PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c) : PacketAtom C).function.smooth
            (rCc c hc)).mono (fun y hy => hrCcs c hc hy.1)).congr (fun y hy => hrCce c hc hy.1)
        obtain ⟨W', v', hW', hxW', hat', hreg', hid⟩ := composite_local_of_jets
          (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
            (E_base i)) sign j (PacketAtom.background sign j l)
          (fun c => PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c))
          Bt.truncation.terms hz.1.1
          (fun c hc => by
            show z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i)).backgroundRawDomain l sign (PacketLabel.child j 0 c)
            rw [derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO A_base E_base i l sign _]
            exact (Bt.evaluation i).atom_domains _ (compositeFormula_mem_child (C0 := C) sign j
              (PacketAtom.background sign j l) (fun c => PacketAtom.backgroundRaw l sign
                (PacketLabel.child j 0 c)) _ c (Finset.mem_toList.mpr hc)) hzB)
          hz.1 (vC (PacketAtom.background sign j l)) (fun y => (C.logarithm sign j j).value rEl y)
          (fun c y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c)) y) U hU hxU hPc hRc
          hCc' hpar hlog hchl
        refine ⟨W', v', hW', hxW', hat', hreg', fun word => ?_⟩
        -- the base formula's jets are those of its composite; the logarithm is matched if present
        have hlogEq : complexIndependentJet word (transitionComposite (vC (PacketAtom.background sign j l))
            (fun c y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c)) y)
            (vC (PacketAtom.logarithm sign j j)) Bt.truncation.terms) ((A_base.test i).input z) =
            complexIndependentJet word (transitionComposite (vC (PacketAtom.background sign j l))
            (fun c y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c)) y)
            (fun y => (C.logarithm sign j j).value rEl y) Bt.truncation.terms)
            ((A_base.test i).input z) := by
          rcases Finset.eq_empty_or_nonempty Bt.truncation.terms with hE | ⟨c0, hc0⟩
          · rw [hE, transitionComposite_empty, transitionComposite_empty]
          · obtain ⟨rCl, hlT, hlS, hlE⟩ := hat _ (compositeFormula_mem_log (C0 := C) sign j
              (PacketAtom.background sign j l) (fun c => PacketAtom.backgroundRaw l sign
                (PacketLabel.child j 0 c)) _ c0 (Finset.mem_toList.mpr hc0))
            have hJL : JetEqAt (vC (PacketAtom.logarithm sign j j)) (fun y => (C.logarithm sign j j).value rEl y)
                ((A_base.test i).input z) := fun w =>
              (cIJ_congr_on_open hWo hlE w hxW).trans
                (rep_jet_eq ((hlT).trans htEl.symm) (hlS hxW) hrEl w)
            have hVLc : ContDiffOn ℝ (⊤ : ℕ∞) (vC (PacketAtom.logarithm sign j j)) U :=
              (((C.logarithm sign j j).smooth rCl).mono (fun y hy => hlS hy.1)).congr
                (fun y hy => hlE hy.1)
            exact jetEqAt_transitionComposite hU hPc hPc hVLc hRc hCc' hCc' hxU
              (fun w => rfl) hJL (fun c _ w => rfl) word
        exact (hjet word).trans (((congrArg (fun F => complexIndependentJet word F
          ((A_base.test i).input z)) (compositeFormula_eval_transitionComposite sign j
            (PacketAtom.background sign j l) (fun c => PacketAtom.backgroundRaw l sign
              (PacketLabel.child j 0 c)) Bt.truncation.terms vC)).trans hlogEq).trans (hid word).symm)
      · intro i h word hw z hz
        rw [derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
          (PacketLabel.child j 0 0) word z,
          derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign
            ⟨j.val + 1, h⟩ l word z]
        exact Bt.zero_child i h word (hder hw) z (toBase (i := i) (sign := sign) (j := j) hz)
    background_label_transition := by
      intro l sign j α t ht hα0 hl
      have htO : t ∈ O.transitions := htr t ht
      have Bt := B.background_label_transition l sign j α t htO hα0
        (by
          obtain ⟨hmatch,v,hv,rest⟩ := hl
          exact ⟨hmatch,v,huse v hv,rest⟩)
      have htree : (core.backgroundAtlas l).tree = (C.backgroundAtlas l).tree := by
        rw [hbatlas]
      refine
        { truncation :=
            { cutoff := Bt.truncation.cutoff
              deeper := Bt.truncation.deeper
              terms := Bt.truncation.terms
              exact_terms := fun a => by
                rw [htree]
                exact Bt.truncation.exact_terms a }
          truncation_terms := Bt.truncation_terms
          evaluation := fun i => {
            atom_domains := ?_
            jet := (Bt.evaluation i).jet
            local_formula := ?_ }
          estimate := fun i word hw z hz => le_trans
            (Bt.estimate i word (hder hw) z (toBase (i := i) (sign := sign) (j := j) hz))
            (mul_le_mul_of_nonneg_right W.constant_ge (Real.exp_pos _).le)
          }
      · -- atom domains: the parent and the logarithm live on the room; the children are the
        -- base evaluation's background raws, whose domains the prepared evaluation keeps
        intro a ha
        have ha' : a ∈ (compositeFormula sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩)
            (fun c => PacketAtom.backgroundRaw l sign (PacketLabel.child j α c))
            Bt.truncation.terms.toList).atoms := ha
        rcases compositeFormula_atoms_mem sign j _ _ _ a ha' with rfl | rfl | ⟨c, hc, rfl⟩
        · intro z hz
          have hzB := toBase (i := i) (sign := sign) (j := j) hz
          have hz0 := (Bt.evaluation i).atom_domains _ (compositeFormula_mem_parent (C0 := C) sign j
            (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
              (PacketLabel.child j α c)) _) hzB
          show z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
            (E_base i)).backgroundRawDomain l sign ⟨j.castSucc, α⟩
          rw [derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO A_base E_base i l sign _]
          exact hz0
        · intro z hz
          exact hz.1.1
        · intro z hz
          have hzB := toBase (i := i) (sign := sign) (j := j) hz
          have hz0 := (Bt.evaluation i).atom_domains _ (compositeFormula_mem_child (C0 := C) sign j
            (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
              (PacketLabel.child j α c)) _ c hc) hzB
          have hbd : (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i)).backgroundRawDomain l sign (PacketLabel.child j α c) =
              (E_base i).backgroundRawDomain l sign (PacketLabel.child j α c) :=
            (hspec.2.2.1 R O hPO (A_base.test i) (E_base i) l sign
              (PacketLabel.child j α c)).1
          show z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
            (E_base i)).backgroundRawDomain l sign (PacketLabel.child j α c)
          rw [hbd]
          exact hz0
      · intro z hz
        have hzB := toBase (i := i) (sign := sign) (j := j) hz
        obtain ⟨W, vC, hWo, hxW, hat, -, hjet⟩ := (Bt.evaluation i).local_formula z hzB
        have hzR : z ∈ ((A_base.test i).geometry.room sign j).domain := hzB.1.1
        have hzc : ∀ c ∈ Bt.truncation.terms,
            z ∈ (E_base i).backgroundRawDomain l sign (PacketLabel.child j α c) := fun c hc =>
          (Bt.evaluation i).atom_domains _ (compositeFormula_mem_child (C0 := C) sign j
            (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
              (PacketLabel.child j α c)) _ c (Finset.mem_toList.mpr hc)) hzB
        -- base representatives of the parent and of the children, matched with the formula
        obtain ⟨rCp, hpT, hpS, hpE⟩ := hat _ (compositeFormula_mem_parent (C0 := C) sign j
          (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
            (PacketLabel.child j α c)) _)
        have hCc := fun c (hc : c ∈ Bt.truncation.terms) => hat _
          (compositeFormula_mem_child (C0 := C) sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩)
            (fun c => PacketAtom.backgroundRaw l sign (PacketLabel.child j α c)) _ c
            (Finset.mem_toList.mpr hc))
        choose rCc hrCct hrCcs hrCce using hCc
        -- base evaluation representatives at the point
        have hzp : z ∈ (E_base i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ :=
          (Bt.evaluation i).atom_domains _ (compositeFormula_mem_parent (C0 := C) sign j
            (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
              (PacketLabel.child j α c)) _) hzB
        obtain ⟨rEp, hrEp, htEp, hjEp⟩ := liftedEvaluation_rep_at
          ((E_base i).backgroundRaw l sign ⟨j.castSucc, α⟩) hzp
        obtain ⟨rEl, hrEl, htEl, hjEl⟩ := liftedEvaluation_rep_at
          ((E_base i).logarithm sign j j) hzR
        have hEc := fun c (hc : c ∈ Bt.truncation.terms) => liftedEvaluation_rep_at
          ((E_base i).backgroundRaw l sign (PacketLabel.child j α c)) (hzc c hc)
        choose rEc hrEin hrEt hrEj using hEc
        have hpar : ∀ w, ((PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩ : PacketAtom core).evaluation
            (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i))).jet w z = complexIndependentJet w (vC (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩))
              ((A_base.test i).input z) := fun w =>
          ((derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign ⟨j.castSucc, α⟩ w z).trans
            ((hjEp w).trans (rep_jet_eq (htEp.trans hpT.symm) hrEp (hpS hxW) w))).trans
            (cIJ_congr_on_open hWo hpE w hxW).symm
        have hlog : ∀ w, ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
            (E_base i)).logarithm sign j j).jet w z = complexIndependentJet w
              (fun y => (C.logarithm sign j j).value rEl y) ((A_base.test i).input z) := fun w =>
          (derivOutputLogarithm_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j j w z).trans
            (hjEl w)
        have hchl : ∀ c ∈ Bt.truncation.terms, ∀ w,
            ((PacketAtom.backgroundRaw l sign (PacketLabel.child j α c) : PacketAtom core).evaluation
              (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
                (E_base i))).jet w z = complexIndependentJet w
              (fun y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j α c)) y)
              ((A_base.test i).input z) := fun c hc w =>
          ((derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
            (PacketLabel.child j α c) w z).trans ((hrEj c hc w).trans
              (rep_jet_eq ((hrEt c hc).trans (hrCct c hc).symm) (hrEin c hc) (hrCcs c hc hxW) w))).trans
            (cIJ_congr_on_open hWo (hrCce c hc) w hxW).symm
        -- smoothness on the open set where the parent, the logarithm and the children are represented
        let U : Set (ComplexSpace (n + k)) := W ∩ (C.logarithm sign j j).domain rEl
        have hU : IsOpen U := hWo.inter ((C.logarithm sign j j).domain_open rEl)
        have hxU : (A_base.test i).input z ∈ U := ⟨hxW, hrEl⟩
        have hPc : ContDiffOn ℝ (⊤ : ℕ∞) (vC (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩)) U :=
          (((PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩ : PacketAtom C).function.smooth rCp).mono
            (fun y hy => hpS hy.1)).congr (fun y hy => hpE hy.1)
        have hRc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (C.logarithm sign j j).value rEl y) U :=
          ((C.logarithm sign j j).smooth rEl).mono (fun y hy => hy.2)
        have hCc' : ∀ c ∈ Bt.truncation.terms, ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j α c)) y) U :=
          fun c hc => (((PacketAtom.backgroundRaw l sign (PacketLabel.child j α c) : PacketAtom C).function.smooth
            (rCc c hc)).mono (fun y hy => hrCcs c hc hy.1)).congr (fun y hy => hrCce c hc hy.1)
        obtain ⟨W', v', hW', hxW', hat', hreg', hid⟩ := composite_local_of_jets
          (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
            (E_base i)) sign j (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (fun c => PacketAtom.backgroundRaw l sign (PacketLabel.child j α c))
          Bt.truncation.terms (by
            show z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i)).backgroundRawDomain l sign ⟨j.castSucc, α⟩
            rw [derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO A_base E_base i l sign _]
            exact (Bt.evaluation i).atom_domains _ (compositeFormula_mem_parent (C0 := C) sign j
              (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
                (PacketLabel.child j α c)) _) hzB)
          (fun c hc => by
            show z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
              (E_base i)).backgroundRawDomain l sign (PacketLabel.child j α c)
            rw [derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO A_base E_base i l sign _]
            exact (Bt.evaluation i).atom_domains _ (compositeFormula_mem_child (C0 := C) sign j
              (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
                (PacketLabel.child j α c)) _ c (Finset.mem_toList.mpr hc)) hzB)
          hz.1 (vC (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩)) (fun y => (C.logarithm sign j j).value rEl y)
          (fun c y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j α c)) y) U hU hxU hPc hRc
          hCc' hpar hlog hchl
        refine ⟨W', v', hW', hxW', hat', hreg', fun word => ?_⟩
        -- the base formula's jets are those of its composite; the logarithm is matched if present
        have hlogEq : complexIndependentJet word (transitionComposite (vC (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩))
            (fun c y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j α c)) y)
            (vC (PacketAtom.logarithm sign j j)) Bt.truncation.terms) ((A_base.test i).input z) =
            complexIndependentJet word (transitionComposite (vC (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩))
            (fun c y => vC (PacketAtom.backgroundRaw l sign (PacketLabel.child j α c)) y)
            (fun y => (C.logarithm sign j j).value rEl y) Bt.truncation.terms)
            ((A_base.test i).input z) := by
          rcases Finset.eq_empty_or_nonempty Bt.truncation.terms with hE | ⟨c0, hc0⟩
          · rw [hE, transitionComposite_empty, transitionComposite_empty]
          · obtain ⟨rCl, hlT, hlS, hlE⟩ := hat _ (compositeFormula_mem_log (C0 := C) sign j
              (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
                (PacketLabel.child j α c)) _ c0 (Finset.mem_toList.mpr hc0))
            have hJL : JetEqAt (vC (PacketAtom.logarithm sign j j)) (fun y => (C.logarithm sign j j).value rEl y)
                ((A_base.test i).input z) := fun w =>
              (cIJ_congr_on_open hWo hlE w hxW).trans
                (rep_jet_eq ((hlT).trans htEl.symm) (hlS hxW) hrEl w)
            have hVLc : ContDiffOn ℝ (⊤ : ℕ∞) (vC (PacketAtom.logarithm sign j j)) U :=
              (((C.logarithm sign j j).smooth rCl).mono (fun y hy => hlS hy.1)).congr
                (fun y hy => hlE hy.1)
            exact jetEqAt_transitionComposite hU hPc hPc hVLc hRc hCc' hCc' hxU
              (fun w => rfl) hJL (fun c _ w => rfl) word
        exact (hjet word).trans (((congrArg (fun F => complexIndependentJet word F
          ((A_base.test i).input z)) (compositeFormula_eval_transitionComposite sign j
            (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) (fun c => PacketAtom.backgroundRaw l sign
              (PacketLabel.child j α c)) Bt.truncation.terms vC)).trans hlogEq).trans (hid word).symm)
    differentiated_background_join := by
      intro i sign j hj l word hw z hz hr
      rw [derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j l word z,
        derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign
          ⟨j.val + 1, hj⟩ l word z]
      rw [hprecision]
      exact (B.differentiated_background_join i sign j hj l word (hder hw) z ((A_base.test i).weaken_collar_subset hOv hz) (hReadyB hr)).trans
        (mul_le_mul_of_nonneg_right W.constant_ge (Real.exp_pos _).le)
  }
  refine ⟨B', ⟨{
    safe_columns := W.safe_columns
    sources := W.sources
    joins := W.joins
    loss_transport := ?_ }, W.transition_truncation, ?_⟩, rfl, rfl, HEq.rfl, rfl⟩
  · refine ⟨max TB.lossFactor 1, TB.lossOffset, zero_le_one.trans hM1, hlo, ?_, hjoin⟩
    intro eta c heta hc i sign j z cost hz hLC
    have hX : 0 ≤ eta * cost + c :=
      (abs_add_logPlusNorm_nonneg _ _).trans (hLC.2 sign j j le_rfl hz)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro sign' α hα word hw hd
      exact (hraw eta c heta hc i sign j z cost hz hLC sign' α
        (PacketTest.mainLossDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hOv) hα)
        word hw hd).trans
        (le_of_eq (by ring))
    · intro sign' j' α l hl word hw used hd
      try dsimp only at hd ⊢
      have hdB : z ∈ (E_base i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ := by
        rw [← derivOutputBackgroundRawDomain_eq hm T' core hcut ev hspec hPO A_base E_base i l sign'
          ⟨j'.castSucc, α⟩]
        exact hd
      rw [derivOutputBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign'
        ⟨j'.castSucc, α⟩ word z]
      exact (hLC.1.2.1 sign' j' α l (requestedBackgroundLabel_of_larger huse hl) word (hder hw)
        (derivativeBackground_used (T := A_base.test i) hRO
          (PacketTest.backgroundDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hOv) used))
        hdB).trans
        ((loss_scaled_le hX hlo hM1).trans (le_of_eq (by ring)))
    · intro l word hw
      try dsimp only
      rw [derivOutputBackground_jet_eq hm T' core hcut ev hspec hPO A_base E_base i sign j l word z]
      exact (hLC.1.2.2.1 l word (hder hw)).trans
        ((loss_scaled_le hX hlo hM1).trans (le_of_eq (by ring)))
    · intro norm hr hb word hw
      change logPlusNorm ((W.fixed.normalization i sign norm hr).jet word z) ≤ _
      rw [W.normalization_jet i sign norm hr word z]
      exact (hLC.1.2.2.2 norm hr hb word (hder hw)).trans
        ((loss_scaled_le hX hlo hM1).trans (le_of_eq (by ring)))
    · intro sign' j' l hjl hd
      exact (hLC.2 sign' j' l hjl ((A_base.test i).weaken_domain_subset hOv hd)).trans
        ((loss_scaled_le hX hlo hM1).trans (le_of_eq (by ring)))
  · intro l sign j t ht matchAt
    rfl

set_option maxHeartbeats 20000000 in
/-- Complete the differentiated bounds from the supplied full tail bounds
and the same fixed derivative sources, preserving their uniform part.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–489. -/
theorem derivBoundsTransport_of_fixedSourceData {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev) (stable : TailBackstepStable T')

    {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (ι : Type) (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B : DifferentiatedPacketBounds A_base E_base)
    (TB : Hilbert16.OwningSymbols.TailBoundsOn
      (tailRequested (⟨0, hm⟩ : Fin m) 0 (derivativeWindow R O)) T'.atlas A_base E_base B
      (fun i => T'.evaluate (derivativeWindow R O) (rootTailRequest hm (derivativeWindow R O)) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)))
    (W : DerivFixedSourceOutput ((rootPrepare_refines hm T' R).trans hPO)
      A_base E_base B core hcut
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i)))
    (hprecision : W.uniform.joinPrecision = B.joinPrecision) :
    ∃ B' : DifferentiatedPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right
        ((rootPrepare_refines hm T' R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation (rootPrepare hm T')
        (rootPrepare_refines hm T') ev hPO (E_base i)),
      (PreparedBoundsOutput B B' ∧
        (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
          sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
          (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
            (B.background_transition l sign j t
              (((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff)) ∧
      B'.toUniformPacketBounds = W.uniform ∧ B'.joinReserve = W.fixed.joinReserve
 := by
  obtain ⟨B', hB', hUniform, hReserve, _, _⟩ :=
    derivBoundsTransport_retaining_fixedSourceData hm T' core htree hcut hbatlas
      hbackground hlog hcutoff ev hspec hdom stable hPO ι A_base E_base B TB W hprecision
  exact ⟨B', hB', hUniform, hReserve⟩

/-- Differentiated bounds of the derivative core from the derivative tail's bounds and the
packet's, with the source truncations and the packet's background transitions. Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,245–313,356–402,403–489. -/
theorem derivBoundsTransport_with_source_controls {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (theta : PacketRequest m n k b → ℝ)
    (hcontrols : SourceTruncatedTailFactorTransport T' theta) (stable : TailBackstepStable T') (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev)
    (hfringe : FringeCovered hm T') :
    ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (rootPrepare hm T' R).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
      (B : DifferentiatedPacketBounds A_base E_base),
      PacketLabelGrowth A_base E_base (rootPrepare hm T' R) K →
      derivSideNeed hm T' R K ≤ R.minimumSideWeight →
      ∃ B' : DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right
          ((rootPrepare_refines hm T' R).trans hPO)) rfl)
        (fun i => preparedOverlayEvaluation (rootPrepare hm T')
          (rootPrepare_refines hm T') ev hPO (E_base i)),
        PreparedBoundsOutput B B' ∧
        DerivativeUniformSourceFactors B core hcut B'.toUniformPacketBounds
          (min 1 (theta (derivativeWindow R O))) ∧
        B'.joinPrecision = B.joinPrecision ∧ B.joinReserve ≤ B'.joinReserve ∧
        (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
          sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
          (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
            (B.background_transition l sign j t
              (((rootPrepare_refines hm T' R).trans hPO).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff) := by
  intro ι R O hPO A_base E_base K B hK hS
  obtain ⟨TB, W, hfactor, htrunc, hjoin, hcommon, hreserve, horigins⟩ :=
    derivFixedSourceData_with_source_controls hm T' theta hcontrols stable core htree hcut hbatlas
      hbackground hlog hcutoff ev hspec hdom hfringe hPO ι A_base E_base K B hK hS
  obtain ⟨B', ⟨hB', htransitions, hbackgrounds⟩, hUB, hfixedReserve⟩ :=
    derivBoundsTransport_of_fixedSourceData hm T' core htree hcut hbatlas hbackground hlog
      hcutoff ev hspec hdom stable hPO ι A_base E_base B TB W hjoin
  refine ⟨B', hB', ?_, ?_, ?_, htransitions, hbackgrounds⟩
  · rw [hUB]
    exact horigins
  · change B'.toUniformPacketBounds.joinPrecision = _
    rw [hUB]
    exact hjoin
  · rw [hfixedReserve]
    exact hreserve

/-- Differentiated bounds of the derivative core from the derivative tail's bounds and the
packet's, with the source truncations and the packet's background transitions. Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,245–313,356–402,403–489. -/
theorem derivBoundsTransport {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (theta : PacketRequest m n k b → ℝ)
    (hcontrols : SourceTruncatedTailFactorTransport T' theta) (stable : TailBackstepStable T')
    (core : PacketCore Tag F n b) (htree : core.tree = T'.atlas.tree)
    (hcut : core.Cutoff = C.Cutoff)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev) (hdom : DerivEvaluateDomains hm T' core ev)
    (hfringe : FringeCovered hm T') :
    SourceBoundsTransport (rootPrepare hm T') (rootPrepare_refines hm T') ev
      (derivSideNeed hm T') := by
  intro ι R O hPO A_base E_base K B hK hS
  obtain ⟨B', hB', _, _, _, htr, hbg⟩ :=
    derivBoundsTransport_with_source_controls hm T' theta hcontrols stable core htree hcut hbatlas
      hbackground hlog hcutoff ev hspec hdom hfringe ι R O hPO A_base E_base K B hK hS
  exact ⟨B', hB', htr, hbg⟩

end Hilbert16.IndependentDerivatives
