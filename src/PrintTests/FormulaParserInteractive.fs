module FormulaParserInteractive
open FSharp.Text.Lexing
open System
open System.Text
open ProofSyntax
open FormulaParser

let parseFormula (s : string) : Formula =
    FormulaParser.Formula FormulaLexer.Token <| LexBuffer<_>.FromString s

let simpleInteractive () =
    let mutable keep_running = true
    while keep_running do
        printf "Formula: "
        let formula_inp = Console.ReadLine()
        if formula_inp = "" then keep_running <- false
        else
            let formula = parseFormula formula_inp
            printfn "Pretty printed formula: %s" (ppFormula formula)
            printfn "Formula abstract syntax tree: %A" formula