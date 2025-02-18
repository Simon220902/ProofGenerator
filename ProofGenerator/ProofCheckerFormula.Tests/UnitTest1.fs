namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax

[<TestFixture>]
type TestClass () =

    
    [<TestCase("Hello")>]
    [<TestCase("Clean")>]
    [<TestCase("")>]
    member this.TestMethodPassing(name) =
        Assert.That(Neg (Pred (name, [])) = Neg (Pred (name, [])), Is.True)