import Mathlib

open Filter
open scoped BigOperators Topology

/-- A support together with its unique falsifying bit pattern. -/
abbrev LiuZhaoBoundary.Clause (n k : ℕ) :=
  Σ support : {s : Finset (Fin n) // s.card = k}, (↥(support.val) → Bool)

/-- The clauses occupy labeled slots, so repeated clauses are allowed. -/
abbrev LiuZhaoBoundary.Formula (n k m : ℕ) :=
  Fin m → LiuZhaoBoundary.Clause n k

def LiuZhaoBoundary.satisfies {n k : ℕ} (assignment : Fin n → Bool)
    (clause : LiuZhaoBoundary.Clause n k) : Prop :=
  ∃ i : ↥(clause.1.val), assignment i.val ≠ clause.2 i

noncomputable def LiuZhaoBoundary.solutionCount {n k m : ℕ}
    (formula : LiuZhaoBoundary.Formula n k m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun assignment : Fin n → Bool =>
    ∀ slot : Fin m, LiuZhaoBoundary.satisfies assignment (formula slot))).card

/-- The uniform law on formulas makes each slot an independent uniform clause.
Each support has the same number of bit patterns. -/
noncomputable def LiuZhaoBoundary.countMass (n k m x : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun formula : LiuZhaoBoundary.Formula n k m =>
    LiuZhaoBoundary.solutionCount formula = x)).card : ℝ) /
      (Fintype.card (LiuZhaoBoundary.Formula n k m) : ℝ)

noncomputable def LiuZhaoBoundary.failureProb (k : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ k

noncomputable def LiuZhaoBoundary.poissonMass (rate : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-rate) * rate ^ j / (Nat.factorial j : ℝ)

/-- A total of x can use at most x summands, and each Poisson mark is at most x. -/
noncomputable def LiuZhaoBoundary.limitMass (a lam : ℝ) (x : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (x + 1),
    LiuZhaoBoundary.poissonMass (lam * Real.exp (-(a / 2))) l *
      (∑ marks : Fin l → Fin (x + 1),
        if (∑ i : Fin l, (2 : ℕ) ^ (marks i).val) = x then
          ∏ i : Fin l, LiuZhaoBoundary.poissonMass (a / 2) (marks i).val
        else 0)

def wishpool_target_prop : Prop :=
  ∀ (N K M : ℕ → ℕ) (a lam : ℝ),
    StrictMono N →
    (∀ j : ℕ, 2 ≤ K j ∧ K j ≤ N j) →
    0 < a → 0 < lam →
    Tendsto (fun j : ℕ => (N j : ℝ) * LiuZhaoBoundary.failureProb (K j))
      atTop (𝓝 a) →
    Tendsto (fun j : ℕ =>
      (2 : ℝ) ^ (N j) * (1 - LiuZhaoBoundary.failureProb (K j)) ^ (M j))
      atTop (𝓝 lam) →
    ∀ x : ℕ,
      Tendsto (fun j : ℕ => LiuZhaoBoundary.countMass (N j) (K j) (M j) x)
        atTop (𝓝 (LiuZhaoBoundary.limitMass a lam x))
