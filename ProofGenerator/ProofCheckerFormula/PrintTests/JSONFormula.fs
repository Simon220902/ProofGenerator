module JSONFormula

open System.Text.Json
open System.Text.Json.Serialization
open ProofSyntax

let tryItOut () =
    let options = JsonSerializerOptions()
    options.WriteIndented <- true
    options.Converters.Add(JsonFSharpConverter()) // Required for proper DU handling
    let formula = Con (Eq (Var "x", Fun("f", [Var "x"; Var "y"])), Pred ("P", [Var "x"; Var "y"]))
    let formulas = [(formula, formula); (formula, formula);(formula, formula)]

    // Serialize
    let json = JsonSerializer.Serialize(formulas, options)
    // System.IO.File.WriteAllText("ast.json", json)
    printfn "JSON: %s" json

    // Deserialize
    let loadedFormula = JsonSerializer.Deserialize<List<Formula*Formula>>(json, options)
    printfn "LOADED FORMULA: %A" loadedFormula