import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalRecords.FlagPacketStatements
/-!
# Primitive flag-map transport along shifted coordinates (helpers)

A shifted flag chart reuses the same ordinary/free domains, scales and
backgrounds with a reindexed reference. Primary combinations and clock
expressions transport with identical coefficients and constructors; only
reference-indexed limits need reindexing (forward composition, plus tail
reflection for the mixed maximum witness). The model case split lives in a
helper with `model` as a variable so `cases … generalizing` refines cleanly.
-/

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- Transported primaries keep coefficients and ordinary inputs; only the
ordinary-domain proofs are rewritten (values/scales enter `eval`). -/
def transportPrimary {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : RealFlagCoordinates F n b}
    (hOrd : C'.ordinaryDomain = C.ordinaryDomain)
    (p : PrimaryCombination C) : PrimaryCombination C' where
  coefficient := p.coefficient
  ordinary :=
    ⟨p.ordinary.value, by simpa [hOrd] using p.ordinary.analytic, p.ordinary.bound,
      p.ordinary.bound_positive,
      fun t ht => p.ordinary.bounded t (by simpa [hOrd] using ht)⟩
  positive_leading := p.positive_leading
  primary_logs := p.primary_logs
  polynomial_logs := p.polynomial_logs

/-- Rewriting the ordinary domain preserves primary evaluations once scales
agree as functions (only `value` functions and scales enter `eval`). -/
theorem transportPrimary_eval {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : RealFlagCoordinates F n b}
    (hScale : C'.scale = C.scale)
    (hOrd : C'.ordinaryDomain = C.ordinaryDomain)
    (p : PrimaryCombination C) (x : Space (n + k)) :
    (transportPrimary hOrd p).eval x = p.eval x := by
  simp only [PrimaryCombination.eval, transportPrimary, hScale]

/-- Clock expressions transport with identical constructors. -/
def transportClock {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : RealFlagCoordinates F n b}
    {primary : Fin r → PrimaryCombination C}
    (hOrd : C'.ordinaryDomain = C.ordinaryDomain)
    (prim' : Fin r → PrimaryCombination C')
    (e : ClockExpression C r primary) : ClockExpression C' r prim' :=
  match e with
  | .primary i => .primary i
  | .ordinary v =>
    .ordinary ⟨v.value, by simpa [hOrd] using v.analytic, v.bound,
      v.bound_positive, fun t ht => v.bounded t (by simpa [hOrd] using ht)⟩

/-- A transported clock is a primary clock exactly at the same index. -/
theorem transportClock_eq_primary {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : RealFlagCoordinates F n b}
    {primary : Fin r → PrimaryCombination C}
    (hOrd : C'.ordinaryDomain = C.ordinaryDomain)
    (prim' : Fin r → PrimaryCombination C')
    {e : ClockExpression C r primary} {i : Fin r}
    (h : transportClock hOrd prim' e = .primary i) : e = .primary i := by
  cases e with
  | primary j =>
    have h' : (ClockExpression.primary j : ClockExpression C' r prim') = .primary i := h
    cases h'
    rfl
  | ordinary v => cases h

/-- Transport preserves `IsPrimary` (same constructors). -/
theorem transportClock_isPrimary {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : RealFlagCoordinates F n b}
    {primary : Fin r → PrimaryCombination C}
    (hOrd : C'.ordinaryDomain = C.ordinaryDomain)
    (prim' : Fin r → PrimaryCombination C')
    (e : ClockExpression C r primary) :
    (transportClock hOrd prim' e).IsPrimary ↔ e.IsPrimary := by
  cases e with
  | primary i => rfl
  | ordinary v => rfl

/-- Transport preserves clock evaluations once primaries/scales agree. -/
theorem transportClock_eval {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : RealFlagCoordinates F n b}
    {primary : Fin r → PrimaryCombination C}
    (hScale : C'.scale = C.scale)
    (hOrd : C'.ordinaryDomain = C.ordinaryDomain)
    (prim' : Fin r → PrimaryCombination C')
    (hPrimEval : ∀ (r : Fin r) (x : Space (n + k)),
      (prim' r).eval x = (primary r).eval x)
    (e : ClockExpression C r primary) (x : Space (n + k)) :
    (transportClock hOrd prim' e).eval x = e.eval x := by
  cases e with
  | primary i =>
    simp only [transportClock, ClockExpression.eval]
    exact hPrimEval i x
  | ordinary v =>
    simp only [transportClock, ClockExpression.eval]

/-- Full flag-map transport with `model` as a variable, so the case split
refines cleanly (`cases … generalizing`). Tail data (`N₀`, `sub=·+N₀`)
reflects mixed maximum-witness limits via `tailTendsto_proof`. -/
theorem primitiveMapTransport_proof {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n}
    (model : PrimitiveCertificate K) (C C' : RealFlagCoordinates F n b)
    (sub : ℕ → ℕ) (N₀ : ℕ) (hsub : sub = fun q => q + N₀)
    (hOrd : C'.ordinaryDomain = C.ordinaryDomain)
    (hScale : C'.scale = C.scale)
    (hRef : ∀ q, C'.reference q = C.reference (sub q))
    (hDom : C'.domain = C.domain)
    (hsubT : Tendsto sub atTop atTop)
    (A : PrimitiveFlagMap model C) :
    ∃ A' : PrimitiveFlagMap model C', A'.arguments = A.arguments := by
  revert A
  cases hm : model with
  | additiveA S c =>
    intro A
    set prim' : Fin A.primaryCount → PrimaryCombination C' :=
      fun r => transportPrimary hOrd (A.primary r) with hprim'def
    have hPrimEval : ∀ (r : Fin A.primaryCount) (x : Space (n + k)),
        (prim' r).eval x = (A.primary r).eval x := by
      intro r x
      exact transportPrimary_eval hScale hOrd (A.primary r) x
    set clock' : Fin 2 → ClockExpression C' A.primaryCount prim' :=
      fun ck => transportClock hOrd prim' (A.clockExpression ck) with hclock'def
    have hIsPrim : ∀ ck, (clock' ck).IsPrimary ↔ (A.clockExpression ck).IsPrimary := by
      intro ck
      exact transportClock_isPrimary hOrd prim' (A.clockExpression ck)
    have hClockEval : ∀ (ck : Fin 2) (x : Space (n + k)),
        (clock' ck).eval x = (A.clockExpression ck).eval x := by
      intro ck x
      exact transportClock_eval hScale hOrd prim' hPrimEval (A.clockExpression ck) x
    have hOld := A.large_clock_regime
    obtain ⟨hprim1, hrat, hclock⟩ := hOld
    refine ⟨⟨A.primaryCount, prim', A.arguments,
      (by simpa [hDom] using A.arguments_analytic),
      (fun x hx => A.admitted x (by simpa [hDom] using hx)), clock',
      (fun x hx ck => by rw [hClockEval ck x]; exact A.clock_identity x (by simpa [hDom] using hx) ck),
      A.boundedArguments, (by simpa [hOrd] using A.bounded_analytic),
      (fun x hx => A.bounded_identity x (by simpa [hDom] using hx)), ?_⟩, rfl⟩
    refine ⟨(hIsPrim 1).mpr hprim1, ?_, ?_⟩
    · simpa [Function.comp_def, hRef] using hrat.comp hsubT
    · rcases hclock with ⟨hdiv0, hi0⟩ | ⟨q₀, hq0, hlim0⟩
      · exact Or.inl ⟨by simpa [Function.comp_def, hRef] using hdiv0.comp hsubT,
          (hIsPrim 0).mpr hi0⟩
      · exact Or.inr ⟨q₀, hq0, by simpa [Function.comp_def, hRef] using hlim0.comp hsubT⟩
  | additiveB S c =>
    intro A
    set prim' : Fin A.primaryCount → PrimaryCombination C' :=
      fun r => transportPrimary hOrd (A.primary r) with hprim'def
    have hPrimEval : ∀ (r : Fin A.primaryCount) (x : Space (n + k)),
        (prim' r).eval x = (A.primary r).eval x := by
      intro r x
      exact transportPrimary_eval hScale hOrd (A.primary r) x
    set clock' : Fin 2 → ClockExpression C' A.primaryCount prim' :=
      fun ck => transportClock hOrd prim' (A.clockExpression ck) with hclock'def
    have hIsPrim : ∀ ck, (clock' ck).IsPrimary ↔ (A.clockExpression ck).IsPrimary := by
      intro ck
      exact transportClock_isPrimary hOrd prim' (A.clockExpression ck)
    have hClockEval : ∀ (ck : Fin 2) (x : Space (n + k)),
        (clock' ck).eval x = (A.clockExpression ck).eval x := by
      intro ck x
      exact transportClock_eval hScale hOrd prim' hPrimEval (A.clockExpression ck) x
    have hOld := A.large_clock_regime
    obtain ⟨hprim1, hrat, hclock⟩ := hOld
    refine ⟨⟨A.primaryCount, prim', A.arguments,
      (by simpa [hDom] using A.arguments_analytic),
      (fun x hx => A.admitted x (by simpa [hDom] using hx)), clock',
      (fun x hx ck => by rw [hClockEval ck x]; exact A.clock_identity x (by simpa [hDom] using hx) ck),
      A.boundedArguments, (by simpa [hOrd] using A.bounded_analytic),
      (fun x hx => A.bounded_identity x (by simpa [hDom] using hx)), ?_⟩, rfl⟩
    refine ⟨(hIsPrim 1).mpr hprim1, ?_, ?_⟩
    · simpa [Function.comp_def, hRef] using hrat.comp hsubT
    · rcases hclock with ⟨hdiv0, hi0⟩ | ⟨q₀, hq0, hlim0⟩
      · exact Or.inl ⟨by simpa [Function.comp_def, hRef] using hdiv0.comp hsubT,
          (hIsPrim 0).mpr hi0⟩
      · exact Or.inr ⟨q₀, hq0, by simpa [Function.comp_def, hRef] using hlim0.comp hsubT⟩
  | layer S c =>
    intro A
    set prim' : Fin A.primaryCount → PrimaryCombination C' :=
      fun r => transportPrimary hOrd (A.primary r) with hprim'def
    have hPrimEval : ∀ (r : Fin A.primaryCount) (x : Space (n + k)),
        (prim' r).eval x = (A.primary r).eval x := by
      intro r x
      exact transportPrimary_eval hScale hOrd (A.primary r) x
    set clock' : Fin 2 → ClockExpression C' A.primaryCount prim' :=
      fun ck => transportClock hOrd prim' (A.clockExpression ck) with hclock'def
    have hIsPrim : ∀ ck, (clock' ck).IsPrimary ↔ (A.clockExpression ck).IsPrimary := by
      intro ck
      exact transportClock_isPrimary hOrd prim' (A.clockExpression ck)
    have hClockEval : ∀ (ck : Fin 2) (x : Space (n + k)),
        (clock' ck).eval x = (A.clockExpression ck).eval x := by
      intro ck x
      exact transportClock_eval hScale hOrd prim' hPrimEval (A.clockExpression ck) x
    have hOld := A.large_clock_regime
    obtain ⟨hp0, hdiv0⟩ := hOld
    refine ⟨⟨A.primaryCount, prim', A.arguments,
      (by simpa [hDom] using A.arguments_analytic),
      (fun x hx => A.admitted x (by simpa [hDom] using hx)), clock',
      (fun x hx ck => by rw [hClockEval ck x]; exact A.clock_identity x (by simpa [hDom] using hx) ck),
      A.boundedArguments, (by simpa [hOrd] using A.bounded_analytic),
      (fun x hx => A.bounded_identity x (by simpa [hDom] using hx)), ?_⟩, rfl⟩
    refine ⟨(hIsPrim 0).mpr hp0, ?_⟩
    simpa [Function.comp_def, hRef] using hdiv0.comp hsubT
  | stable S c =>
    intro A
    set prim' : Fin A.primaryCount → PrimaryCombination C' :=
      fun r => transportPrimary hOrd (A.primary r) with hprim'def
    have hPrimEval : ∀ (r : Fin A.primaryCount) (x : Space (n + k)),
        (prim' r).eval x = (A.primary r).eval x := by
      intro r x
      exact transportPrimary_eval hScale hOrd (A.primary r) x
    set clock' : Fin 2 → ClockExpression C' A.primaryCount prim' :=
      fun ck => transportClock hOrd prim' (A.clockExpression ck) with hclock'def
    have hIsPrim : ∀ ck, (clock' ck).IsPrimary ↔ (A.clockExpression ck).IsPrimary := by
      intro ck
      exact transportClock_isPrimary hOrd prim' (A.clockExpression ck)
    have hClockEval : ∀ (ck : Fin 2) (x : Space (n + k)),
        (clock' ck).eval x = (A.clockExpression ck).eval x := by
      intro ck x
      exact transportClock_eval hScale hOrd prim' hPrimEval (A.clockExpression ck) x
    have hOld := A.large_clock_regime
    obtain ⟨hp0, hdiv0⟩ := hOld
    refine ⟨⟨A.primaryCount, prim', A.arguments,
      (by simpa [hDom] using A.arguments_analytic),
      (fun x hx => A.admitted x (by simpa [hDom] using hx)), clock',
      (fun x hx ck => by rw [hClockEval ck x]; exact A.clock_identity x (by simpa [hDom] using hx) ck),
      A.boundedArguments, (by simpa [hOrd] using A.bounded_analytic),
      (fun x hx => A.bounded_identity x (by simpa [hDom] using hx)), ?_⟩, rfl⟩
    refine ⟨(hIsPrim 0).mpr hp0, ?_⟩
    simpa [Function.comp_def, hRef] using hdiv0.comp hsubT
  | mixed S c =>
    intro A
    set prim' : Fin A.primaryCount → PrimaryCombination C' :=
      fun r => transportPrimary hOrd (A.primary r) with hprim'def
    have hPrimEval : ∀ (r : Fin A.primaryCount) (x : Space (n + k)),
        (prim' r).eval x = (A.primary r).eval x := by
      intro r x
      exact transportPrimary_eval hScale hOrd (A.primary r) x
    set clock' : Fin 2 → ClockExpression C' A.primaryCount prim' :=
      fun ck => transportClock hOrd prim' (A.clockExpression ck) with hclock'def
    have hIsPrim : ∀ ck, (clock' ck).IsPrimary ↔ (A.clockExpression ck).IsPrimary := by
      intro ck
      exact transportClock_isPrimary hOrd prim' (A.clockExpression ck)
    have hClockEval : ∀ (ck : Fin 2) (x : Space (n + k)),
        (clock' ck).eval x = (A.clockExpression ck).eval x := by
      intro ck x
      exact transportClock_eval hScale hOrd prim' hPrimEval (A.clockExpression ck) x
    have hEvalRef : ∀ (r : Fin A.primaryCount) (q : ℕ),
        (prim' r).eval (C'.reference q) =
          (A.primary r).eval (C.reference (sub q)) := by
      intro r q
      rw [hPrimEval r (C'.reference q), hRef q]
    have hOld := A.large_clock_regime
    obtain ⟨hp0, hp1, hdiv0, hdiv1, hlim, hmax⟩ := hOld
    refine ⟨⟨A.primaryCount, prim', A.arguments,
      (by simpa [hDom] using A.arguments_analytic),
      (fun x hx => A.admitted x (by simpa [hDom] using hx)), clock',
      (fun x hx ck => by rw [hClockEval ck x]; exact A.clock_identity x (by simpa [hDom] using hx) ck),
      A.boundedArguments, (by simpa [hOrd] using A.bounded_analytic),
      (fun x hx => A.bounded_identity x (by simpa [hDom] using hx)), ?_⟩, rfl⟩
    refine ⟨(hIsPrim 0).mpr hp0, (hIsPrim 1).mpr hp1, ?_, ?_, ?_, ?_⟩
    · simpa [Function.comp_def, hRef] using hdiv0.comp hsubT
    · simpa [Function.comp_def, hRef] using hdiv1.comp hsubT
    · intro hd
      simpa [Function.comp_def, hRef] using (hlim hd).comp hsubT
    · intro hrat
      have tailRefl : ∀ (f : ℕ → ℝ) (l : Filter ℝ),
          Tendsto (f ∘ fun q => q + N₀) atTop l → Tendsto f atTop l := by
        intro f l h
        rw [Filter.tendsto_def] at h ⊢
        intro s hs
        have hev := h s hs
        obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.mp hev
        refine Filter.mem_atTop_sets.mpr ⟨N₁ + N₀, fun q hq => ?_⟩
        have hq0 : N₀ ≤ q := by omega
        have hmem' : f ((q - N₀) + N₀) ∈ s := hN₁ (q - N₀) (by omega)
        have heq : (q - N₀) + N₀ = q := Nat.sub_add_cancel hq0
        rwa [heq] at hmem'
      rcases hrat with h0 | htop
      · have h0orig : Tendsto (fun q => (PrimitiveCertificate.mixed S c).clock 1
            (A.arguments (C.reference q)) /
            (PrimitiveCertificate.mixed S c).clock 0 (A.arguments (C.reference q)))
            atTop (𝓝 0) := by
          have h0c : Tendsto ((fun q => (PrimitiveCertificate.mixed S c).clock 1
              (A.arguments (C.reference q)) /
              (PrimitiveCertificate.mixed S c).clock 0
                (A.arguments (C.reference q))) ∘ sub) atTop (𝓝 0) := by
            simpa [Function.comp_def, hRef] using h0
          rw [hsub] at h0c
          exact tailRefl _ _ h0c
        obtain ⟨r, hr⟩ := hmax (Or.inl h0orig)
        refine ⟨r, hr.imp (fun hr q => by rw [hEvalRef r q]; simpa [hRef] using hr (sub q)) ?_⟩
        intro rows p₀ p₁ l₀ l₁ i h₀ h₁
        exact rows p₀ p₁ l₀ l₁ i (transportClock_eq_primary hOrd prim' h₀)
          (transportClock_eq_primary hOrd prim' h₁)
      · have htopOrig : Tendsto (fun q => (PrimitiveCertificate.mixed S c).clock 1
            (A.arguments (C.reference q)) /
            (PrimitiveCertificate.mixed S c).clock 0 (A.arguments (C.reference q)))
            atTop atTop := by
          have htopc : Tendsto ((fun q => (PrimitiveCertificate.mixed S c).clock 1
              (A.arguments (C.reference q)) /
              (PrimitiveCertificate.mixed S c).clock 0
                (A.arguments (C.reference q))) ∘ sub) atTop atTop := by
            simpa [Function.comp_def, hRef] using htop
          rw [hsub] at htopc
          exact tailRefl _ _ htopc
        obtain ⟨r, hr⟩ := hmax (Or.inr htopOrig)
        refine ⟨r, hr.imp (fun hr q => by rw [hEvalRef r q]; simpa [hRef] using hr (sub q)) ?_⟩
        intro rows p₀ p₁ l₀ l₁ i h₀ h₁
        exact rows p₀ p₁ l₀ l₁ i (transportClock_eq_primary hOrd prim' h₀)
          (transportClock_eq_primary hOrd prim' h₁)

#print axioms transportPrimary

end Hilbert16.TerminalRecords
