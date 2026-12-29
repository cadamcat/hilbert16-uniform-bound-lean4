import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.RootAtlasPayments
import Hilbert16.CleanRoom.Calculus.WindowRootAtlasReading
/-! # The common central root in the differentiated window estimates -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift}
  {branch : Space (n + k) → Space q} {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ}
  {O : PacketRequest m (n + q) k (Fin.append b u)} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι} {N : ℕ}
  {Y : WindowSheetService G V mark branch J ρ O A (N + 1)}
  {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}
  {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m}
  {κ K p M K₀ p₀ : ℝ} {next : Y.Index → Bool → Fin m → Tag}

/-- The old signed trial estimates also bound the common central
representative, by equality of the represented germs. All other
sources and all terminal coefficients keep their exact payment.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:95–109,233–241,905–922`.
-/
theorem WindowAtlasPaid.onRootAtlas
    (paid : WindowAtlasPaid (contextSymbols S) A₀ clean Y t d H κ K p M K₀ p₀ next)
    (positive : 0 < m) :
    WindowAtlasPaid (contextSymbols S) (rootAtlas A₀ positive) clean Y t d H κ K p M K₀ p₀ next := by
  refine ⟨paid.le, paid.κ0, paid.K0, paid.p0, ?_, paid.common, paid.equations, paid.flat, paid.K₀0, paid.p₀0, paid.follows⟩
  intro source
  cases source with
  | main =>
    intro i sign j α asked z hz clear
    have old := paid.paid .main i sign j α asked z hz clear
    rw [sourceAtlas_band] at old ⊢
    exact old.onRootAtlas positive
  | equation r => exact paid.paid (.equation r)
  | symbol l i im => exact paid.paid (.symbol l i im)

private theorem filled_root_raw (positive : 0 < m) (sign : Bool) (a : PacketLabel m) :
    (filled (rootAtlas A₀ positive)).raw sign a = (rootAtlas (filled A₀) positive).raw sign a := by
  change filledRaw (rootAtlas A₀ positive) sign a = rootRaw (filled A₀) sign a
  by_cases root : a.1 = 0
  · obtain rfl := label_root root
    rw [filledRaw_root, rootRaw_root _ _ root]
    exact rootRaw_root A₀ sign root
  · rw [rootRaw_of_ne _ _ root]
    change filledRaw (rootAtlas A₀ positive) sign a = filledRaw A₀ sign a
    by_cases leaf : a.1.val = m ∧ 0 < m
    · simp only [filledRaw, dif_pos leaf]
      rfl
    · simp only [filledRaw, dif_neg leaf]
      exact rootRaw_of_ne A₀ sign root

/-- At each old trial point, passing to the central function changes
only the depth-zero parent of a main-source transition. The germ, the
truncation, and its differentiated remainder are preserved.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:95–109,494–537`.
-/
theorem PointStepsRead.onRootAtlas {τ : Type} {T : ControlledPacketTests F (Fin.append b u) O τ}
    {point : τ → ℂ} {owner : τ → Bool × Fin m} {mark next : τ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {Z : Finset (Source m q × FlagExponent m)} {β : ℝ}
    {box : Set (ComplexSpace ((n + q) + k))}
    (steps : PointStepsRead (contextSymbols S) A₀ clean T point owner mark next sign j Z β d H K box)
    (positive : 0 < m) :
    PointStepsRead (contextSymbols S) (rootAtlas A₀ positive) clean T point owner mark next sign j Z β d H K box := by
  intro i x hx active label owned z clear high ready input
  obtain ⟨source, ν⟩ := x
  cases source with
  | equation r => exact steps i _ hx active label owned clear high ready input
  | symbol a b c => exact steps i _ hx active label owned clear high ready input
  | main =>
    obtain ⟨cut, small, read⟩ := steps i _ hx active label owned clear high ready input
    refine ⟨cut, small, ?_⟩
    change StepAt ((filled (rootAtlas A₀ positive)).raw sign ⟨j.castSucc, prefixOf j.castSucc ν⟩)
      (fun a => (filled (rootAtlas A₀ positive)).raw sign (PacketLabel.child j (prefixOf j.castSucc ν) a)) _ _ _ _ _ _ _
    have child : (fun a => (filled (rootAtlas A₀ positive)).raw sign (PacketLabel.child j (prefixOf j.castSucc ν) a)) =
        fun a => (rootAtlas (filled A₀) positive).raw sign (PacketLabel.child j (prefixOf j.castSucc ν) a) :=
      funext fun a => filled_root_raw positive sign (PacketLabel.child j (prefixOf j.castSucc ν) a)
    rw [child, filled_root_raw positive]
    exact StepAt.onRootAtlas (V := filled A₀) read positive

/-- The window payment for the main atlas or an unchanged background
may use either root representative. -/
theorem WindowAtlasPaid.onCoreWithRoot {C : PacketCore Tag F (n + q) (Fin.append b u)} (useCentral : Bool)
    (s : Option (Fin m))
    (h : WindowAtlasPaid (contextSymbols S) (SheetService.memberAtlas C s) clean Y t d H κ K p M K₀ p₀ next) :
    WindowAtlasPaid (contextSymbols S) (SheetService.memberAtlas (coreWithRoot C useCentral) s) clean Y t d H κ K p M K₀ p₀ next := by
  cases s with
  | none =>
    cases useCentral with
    | false => rw [coreWithRoot_signed]; exact h
    | true =>
      rw [coreWithRoot_central]
      exact h.onRootAtlas (Nat.zero_lt_of_lt C.firstBand.isLt)
  | some l => exact h

/-- At the root, use the central germ for the main transition and
retain the original background transitions. -/
theorem PointStepsRead.onCoreWithRoot {C : PacketCore Tag F (n + q) (Fin.append b u)}
    {τ : Type} {T : ControlledPacketTests F (Fin.append b u) O τ} {point : τ → ℂ}
    {owner : τ → Bool × Fin m} {mark next : τ → Bool → Fin m → Tag} {sign : Bool} {j : Fin m}
    {Z : Finset (Source m q × FlagExponent m)} {β : ℝ} {box : Set (ComplexSpace ((n + q) + k))}
    (useCentral : Bool) (s : Option (Fin m))
    (h : PointStepsRead (contextSymbols S) (SheetService.memberAtlas C s) clean T point owner mark next sign j Z β d H K box) :
    PointStepsRead (contextSymbols S) (SheetService.memberAtlas (coreWithRoot C useCentral) s) clean
      T point owner mark next sign j Z β d H K box := by
  cases s with
  | none =>
    cases useCentral with
    | false => rw [coreWithRoot_signed]; exact h
    | true =>
      rw [coreWithRoot_central]
      exact h.onRootAtlas (Nat.zero_lt_of_lt C.firstBand.isLt)
  | some l => exact h

end Hilbert16.CleanRoom.Series
